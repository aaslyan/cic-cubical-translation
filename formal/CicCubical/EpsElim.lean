import CicCubical.NonConservativity

/-!
# Formal ε-Elimination and Sharpness Counterexample (Theorems 4a & 4b)

This file formalizes the core calculus `EpsCalc` modeling `CcttS` extended with:
- A signature `Sig := List IndDecl` of top-level parameterless inductive declarations,
- Propositional truncation `trunc` with hProp elimination `truncElim` and witness `truncIsProp`,
- The `ac + lem`-derived existence principle `epsExists ℓ : ∥ EpsTy ℓ ∥₁` (available even
  when `allowEps = false`), and
- Global universe-polymorphic Hilbert choice `eps ℓ : EpsTy ℓ` (gated by `allowEps = true`).

We prove:
- **Theorem 4a (`eps_elim_term` / `eps_elim`):** Every derivation `d : Deriv S true Γ t φ`
  of an `eps`-free hProp `φ` in an `eps`-free well-scoped context `Γ` over an `eps`-free
  signature (`WfSig S false`) has a finite universe footprint `L := derivEpsLevels d` and
  transforms constructively (no `Classical.choice`, no `Quot.sound`) into a derivation
  `Deriv S false Γ t' φ` using only `epsExists` and `truncElim` (no global `eps`).
- **Theorem 4b (`eps_elim_sharp`):** A concrete parameterless inductive `Bad : Type 0`
  whose constructor mentions `eps 0` produces a closed `eps`-free hProp `badProp := ∥ Bad ∥₁`
  that is:
  1. well-typed and provably an hProp in `Deriv badSig false []`,
  2. provable in `Deriv badSig true []` with finite footprint `[0]` and max level `≤ 1`,
  3. strictly blocks `indCtor 0` in `Deriv badSig false` at every universe level, and
  4. has **no** derivation `d : Deriv badSig false [] t' badProp` of level `≤ 1`
     (proved via an explicit `IterSet.V.{1}` model validating `epsExists 0` while mapping
     `Bad` to `∅`).
-/

namespace CicCubical
namespace EpsElim

private theorem congrArg₂ {α β γ : Type _} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private theorem congrArg₃ {α β γ δ : Type _} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  cases ha; cases hb; cases hc; rfl

/-! ## 1. Syntax, Renaming, Substitution, Scoping, and `epsFree` -/

/-- De Bruijn terms of `EpsCalc` (`CcttS` + parameterless inductives + `eps` / `epsExists`). -/
inductive ETerm : Type where
  | var         : Nat → ETerm
  | type        : Nat → ETerm
  | U           : Nat → ETerm
  | ElU         : ETerm → ETerm
  | omega       : ETerm
  | El          : ETerm → ETerm
  | uBool       : ETerm
  | btrue       : ETerm
  | bfalse      : ETerm
  | pi          : ETerm → ETerm → ETerm
  | lam         : ETerm → ETerm → ETerm
  | app         : ETerm → ETerm → ETerm
  | sigma       : ETerm → ETerm → ETerm
  | pair        : ETerm → ETerm → ETerm
  | fst         : ETerm → ETerm
  | snd         : ETerm → ETerm
  | path        : ETerm → ETerm → ETerm → ETerm
  | refl        : ETerm → ETerm → ETerm
  | transport   : ETerm → ETerm → ETerm → ETerm → ETerm → ETerm → ETerm
  | trunc       : ETerm → ETerm
  | truncIn     : ETerm → ETerm
  | truncIsProp : ETerm → ETerm
  | truncElim   : ETerm → ETerm → ETerm → ETerm → ETerm → ETerm
  | eps         : Nat → ETerm
  | epsExists   : Nat → ETerm
  | indTy       : Nat → ETerm
  | indCtor     : Nat → ETerm
deriving DecidableEq

/-- A top-level parameterless inductive declaration in the signature. -/
structure IndDecl where
  name     : Nat
  level    : Nat
  ctorType : ETerm
deriving DecidableEq

abbrev Sig  := List IndDecl
abbrev ECtx := List ETerm

def liftRen (σ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => σ n + 1

def ren (σ : Nat → Nat) : ETerm → ETerm
  | .var x                     => .var (σ x)
  | .type u                    => .type u
  | .U ℓ                       => .U ℓ
  | .ElU A                     => .ElU (ren σ A)
  | .omega                     => .omega
  | .El p                      => .El (ren σ p)
  | .uBool                     => .uBool
  | .btrue                     => .btrue
  | .bfalse                    => .bfalse
  | .pi A B                    => .pi (ren σ A) (ren (liftRen σ) B)
  | .lam A b                   => .lam (ren σ A) (ren (liftRen σ) b)
  | .app f a                   => .app (ren σ f) (ren σ a)
  | .sigma A B                 => .sigma (ren σ A) (ren (liftRen σ) B)
  | .pair a b                  => .pair (ren σ a) (ren σ b)
  | .fst p                     => .fst (ren σ p)
  | .snd p                     => .snd (ren σ p)
  | .path A a b                => .path (ren σ A) (ren σ a) (ren σ b)
  | .refl A a                  => .refl (ren σ A) (ren σ a)
  | .transport A P a b p u     =>
      .transport (ren σ A) (ren (liftRen σ) P) (ren σ a) (ren σ b) (ren σ p) (ren σ u)
  | .trunc A                   => .trunc (ren σ A)
  | .truncIn a                 => .truncIn (ren σ a)
  | .truncIsProp A             => .truncIsProp (ren σ A)
  | .truncElim A B w f t       =>
      .truncElim (ren σ A) (ren σ B) (ren σ w) (ren σ f) (ren σ t)
  | .eps ℓ                     => .eps ℓ
  | .epsExists ℓ               => .epsExists ℓ
  | .indTy k                   => .indTy k
  | .indCtor k                 => .indCtor k

def shift (t : ETerm) : ETerm := ren (· + 1) t

def liftSub (σ : Nat → ETerm) : Nat → ETerm
  | 0     => .var 0
  | n + 1 => shift (σ n)

def subst (σ : Nat → ETerm) : ETerm → ETerm
  | .var x                     => σ x
  | .type u                    => .type u
  | .U ℓ                       => .U ℓ
  | .ElU A                     => .ElU (subst σ A)
  | .omega                     => .omega
  | .El p                      => .El (subst σ p)
  | .uBool                     => .uBool
  | .btrue                     => .btrue
  | .bfalse                    => .bfalse
  | .pi A B                    => .pi (subst σ A) (subst (liftSub σ) B)
  | .lam A b                   => .lam (subst σ A) (subst (liftSub σ) b)
  | .app f a                   => .app (subst σ f) (subst σ a)
  | .sigma A B                 => .sigma (subst σ A) (subst (liftSub σ) B)
  | .pair a b                  => .pair (subst σ a) (subst σ b)
  | .fst p                     => .fst (subst σ p)
  | .snd p                     => .snd (subst σ p)
  | .path A a b                => .path (subst σ A) (subst σ a) (subst σ b)
  | .refl A a                  => .refl (subst σ A) (subst σ a)
  | .transport A P a b p u     =>
      .transport (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ b) (subst σ p) (subst σ u)
  | .trunc A                   => .trunc (subst σ A)
  | .truncIn a                 => .truncIn (subst σ a)
  | .truncIsProp A             => .truncIsProp (subst σ A)
  | .truncElim A B w f t       =>
      .truncElim (subst σ A) (subst σ B) (subst σ w) (subst σ f) (subst σ t)
  | .eps ℓ                     => .eps ℓ
  | .epsExists ℓ               => .epsExists ℓ
  | .indTy k                   => .indTy k
  | .indCtor k                 => .indCtor k

def sub0 (a : ETerm) : Nat → ETerm
  | 0     => a
  | n + 1 => .var n

def subst0 (a : ETerm) (t : ETerm) : ETerm := subst (sub0 a) t

/-! ### Renaming & substitution identities (axiom-free, pointwise) -/

theorem liftRen_ext {σ₁ σ₂ : Nat → Nat} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, liftRen σ₁ x = liftRen σ₂ x
  | 0     => rfl
  | n + 1 => congrArg (· + 1) (h n)

theorem ren_ext {σ₁ σ₂ : Nat → Nat} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t, ren σ₁ t = ren σ₂ t
  | .var x => congrArg ETerm.var (h x)
  | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .eps _ | .epsExists _ | .indTy _ | .indCtor _ => rfl
  | .ElU A => congrArg ETerm.ElU (ren_ext h A)
  | .El p => congrArg ETerm.El (ren_ext h p)
  | .pi A B => congrArg₂ ETerm.pi (ren_ext h A) (ren_ext (liftRen_ext h) B)
  | .lam A b => congrArg₂ ETerm.lam (ren_ext h A) (ren_ext (liftRen_ext h) b)
  | .app f a => congrArg₂ ETerm.app (ren_ext h f) (ren_ext h a)
  | .sigma A B => congrArg₂ ETerm.sigma (ren_ext h A) (ren_ext (liftRen_ext h) B)
  | .pair a b => congrArg₂ ETerm.pair (ren_ext h a) (ren_ext h b)
  | .fst p => congrArg ETerm.fst (ren_ext h p)
  | .snd p => congrArg ETerm.snd (ren_ext h p)
  | .path A a b => congrArg₃ ETerm.path (ren_ext h A) (ren_ext h a) (ren_ext h b)
  | .refl A a => congrArg₂ ETerm.refl (ren_ext h A) (ren_ext h a)
  | .transport A P a b p u => by
      dsimp only [ren]
      rw [ren_ext h A, ren_ext (liftRen_ext h) P, ren_ext h a, ren_ext h b, ren_ext h p, ren_ext h u]
  | .trunc A => congrArg ETerm.trunc (ren_ext h A)
  | .truncIn a => congrArg ETerm.truncIn (ren_ext h a)
  | .truncIsProp A => congrArg ETerm.truncIsProp (ren_ext h A)
  | .truncElim A B w f t => by
      dsimp only [ren]
      rw [ren_ext h A, ren_ext h B, ren_ext h w, ren_ext h f, ren_ext h t]

theorem liftRen_id : ∀ x, liftRen id x = id x
  | 0     => rfl
  | _ + 1 => rfl

theorem ren_id : ∀ t, ren id t = t
  | .var _ | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .eps _ | .epsExists _ | .indTy _ | .indCtor _ => rfl
  | .ElU A => congrArg ETerm.ElU (ren_id A)
  | .El p => congrArg ETerm.El (ren_id p)
  | .pi A B => by dsimp only [ren]; rw [ren_id A, ren_ext liftRen_id B, ren_id B]
  | .lam A b => by dsimp only [ren]; rw [ren_id A, ren_ext liftRen_id b, ren_id b]
  | .app f a => congrArg₂ ETerm.app (ren_id f) (ren_id a)
  | .sigma A B => by dsimp only [ren]; rw [ren_id A, ren_ext liftRen_id B, ren_id B]
  | .pair a b => congrArg₂ ETerm.pair (ren_id a) (ren_id b)
  | .fst p => congrArg ETerm.fst (ren_id p)
  | .snd p => congrArg ETerm.snd (ren_id p)
  | .path A a b => congrArg₃ ETerm.path (ren_id A) (ren_id a) (ren_id b)
  | .refl A a => congrArg₂ ETerm.refl (ren_id A) (ren_id a)
  | .transport A P a b p u => by
      dsimp only [ren]
      rw [ren_id A, ren_ext liftRen_id P, ren_id P, ren_id a, ren_id b, ren_id p, ren_id u]
  | .trunc A => congrArg ETerm.trunc (ren_id A)
  | .truncIn a => congrArg ETerm.truncIn (ren_id a)
  | .truncIsProp A => congrArg ETerm.truncIsProp (ren_id A)
  | .truncElim A B w f t => by
      dsimp only [ren]
      rw [ren_id A, ren_id B, ren_id w, ren_id f, ren_id t]

theorem liftRen_comp (σ₁ σ₂ : Nat → Nat) :
    ∀ x, liftRen σ₁ (liftRen σ₂ x) = liftRen (fun y => σ₁ (σ₂ y)) x
  | 0     => rfl
  | _ + 1 => rfl

theorem ren_comp (σ₁ σ₂ : Nat → Nat) :
    ∀ t, ren σ₁ (ren σ₂ t) = ren (fun x => σ₁ (σ₂ x)) t
  | .var _ | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .eps _ | .epsExists _ | .indTy _ | .indCtor _ => rfl
  | .ElU A => congrArg ETerm.ElU (ren_comp σ₁ σ₂ A)
  | .El p => congrArg ETerm.El (ren_comp σ₁ σ₂ p)
  | .pi A B => by
      dsimp only [ren]
      rw [ren_comp σ₁ σ₂ A, ren_comp (liftRen σ₁) (liftRen σ₂) B, ren_ext (liftRen_comp σ₁ σ₂) B]
  | .lam A b => by
      dsimp only [ren]
      rw [ren_comp σ₁ σ₂ A, ren_comp (liftRen σ₁) (liftRen σ₂) b, ren_ext (liftRen_comp σ₁ σ₂) b]
  | .app f a => congrArg₂ ETerm.app (ren_comp σ₁ σ₂ f) (ren_comp σ₁ σ₂ a)
  | .sigma A B => by
      dsimp only [ren]
      rw [ren_comp σ₁ σ₂ A, ren_comp (liftRen σ₁) (liftRen σ₂) B, ren_ext (liftRen_comp σ₁ σ₂) B]
  | .pair a b => congrArg₂ ETerm.pair (ren_comp σ₁ σ₂ a) (ren_comp σ₁ σ₂ b)
  | .fst p => congrArg ETerm.fst (ren_comp σ₁ σ₂ p)
  | .snd p => congrArg ETerm.snd (ren_comp σ₁ σ₂ p)
  | .path A a b => congrArg₃ ETerm.path (ren_comp σ₁ σ₂ A) (ren_comp σ₁ σ₂ a) (ren_comp σ₁ σ₂ b)
  | .refl A a => congrArg₂ ETerm.refl (ren_comp σ₁ σ₂ A) (ren_comp σ₁ σ₂ a)
  | .transport A P a b p u => by
      dsimp only [ren]
      rw [ren_comp σ₁ σ₂ A, ren_comp (liftRen σ₁) (liftRen σ₂) P, ren_ext (liftRen_comp σ₁ σ₂) P,
          ren_comp σ₁ σ₂ a, ren_comp σ₁ σ₂ b, ren_comp σ₁ σ₂ p, ren_comp σ₁ σ₂ u]
  | .trunc A => congrArg ETerm.trunc (ren_comp σ₁ σ₂ A)
  | .truncIn a => congrArg ETerm.truncIn (ren_comp σ₁ σ₂ a)
  | .truncIsProp A => congrArg ETerm.truncIsProp (ren_comp σ₁ σ₂ A)
  | .truncElim A B w f t => by
      dsimp only [ren]
      rw [ren_comp σ₁ σ₂ A, ren_comp σ₁ σ₂ B, ren_comp σ₁ σ₂ w, ren_comp σ₁ σ₂ f, ren_comp σ₁ σ₂ t]

theorem liftSub_ext {σ₁ σ₂ : Nat → ETerm} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, liftSub σ₁ x = liftSub σ₂ x
  | 0     => rfl
  | n + 1 => congrArg shift (h n)

theorem subst_ext {σ₁ σ₂ : Nat → ETerm} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t, subst σ₁ t = subst σ₂ t
  | .var x => h x
  | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .eps _ | .epsExists _ | .indTy _ | .indCtor _ => rfl
  | .ElU A => congrArg ETerm.ElU (subst_ext h A)
  | .El p => congrArg ETerm.El (subst_ext h p)
  | .pi A B => congrArg₂ ETerm.pi (subst_ext h A) (subst_ext (liftSub_ext h) B)
  | .lam A b => congrArg₂ ETerm.lam (subst_ext h A) (subst_ext (liftSub_ext h) b)
  | .app f a => congrArg₂ ETerm.app (subst_ext h f) (subst_ext h a)
  | .sigma A B => congrArg₂ ETerm.sigma (subst_ext h A) (subst_ext (liftSub_ext h) B)
  | .pair a b => congrArg₂ ETerm.pair (subst_ext h a) (subst_ext h b)
  | .fst p => congrArg ETerm.fst (subst_ext h p)
  | .snd p => congrArg ETerm.snd (subst_ext h p)
  | .path A a b => congrArg₃ ETerm.path (subst_ext h A) (subst_ext h a) (subst_ext h b)
  | .refl A a => congrArg₂ ETerm.refl (subst_ext h A) (subst_ext h a)
  | .transport A P a b p u => by
      dsimp only [subst]
      rw [subst_ext h A, subst_ext (liftSub_ext h) P, subst_ext h a, subst_ext h b, subst_ext h p, subst_ext h u]
  | .trunc A => congrArg ETerm.trunc (subst_ext h A)
  | .truncIn a => congrArg ETerm.truncIn (subst_ext h a)
  | .truncIsProp A => congrArg ETerm.truncIsProp (subst_ext h A)
  | .truncElim A B w f t => by
      dsimp only [subst]
      rw [subst_ext h A, subst_ext h B, subst_ext h w, subst_ext h f, subst_ext h t]

theorem liftSub_ren (ρ : Nat → ETerm) (σ : Nat → Nat) :
    ∀ x, liftSub ρ (liftRen σ x) = liftSub (fun y => ρ (σ y)) x
  | 0     => rfl
  | _ + 1 => rfl

theorem subst_ren (ρ : Nat → ETerm) (σ : Nat → Nat) :
    ∀ t, subst ρ (ren σ t) = subst (fun x => ρ (σ x)) t
  | .var _ | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .eps _ | .epsExists _ | .indTy _ | .indCtor _ => rfl
  | .ElU A => congrArg ETerm.ElU (subst_ren ρ σ A)
  | .El p => congrArg ETerm.El (subst_ren ρ σ p)
  | .pi A B => by
      dsimp only [ren, subst]
      rw [subst_ren ρ σ A, subst_ren (liftSub ρ) (liftRen σ) B, subst_ext (liftSub_ren ρ σ) B]
  | .lam A b => by
      dsimp only [ren, subst]
      rw [subst_ren ρ σ A, subst_ren (liftSub ρ) (liftRen σ) b, subst_ext (liftSub_ren ρ σ) b]
  | .app f a => congrArg₂ ETerm.app (subst_ren ρ σ f) (subst_ren ρ σ a)
  | .sigma A B => by
      dsimp only [ren, subst]
      rw [subst_ren ρ σ A, subst_ren (liftSub ρ) (liftRen σ) B, subst_ext (liftSub_ren ρ σ) B]
  | .pair a b => congrArg₂ ETerm.pair (subst_ren ρ σ a) (subst_ren ρ σ b)
  | .fst p => congrArg ETerm.fst (subst_ren ρ σ p)
  | .snd p => congrArg ETerm.snd (subst_ren ρ σ p)
  | .path A a b => congrArg₃ ETerm.path (subst_ren ρ σ A) (subst_ren ρ σ a) (subst_ren ρ σ b)
  | .refl A a => congrArg₂ ETerm.refl (subst_ren ρ σ A) (subst_ren ρ σ a)
  | .transport A P a b p u => by
      dsimp only [ren, subst]
      rw [subst_ren ρ σ A, subst_ren (liftSub ρ) (liftRen σ) P, subst_ext (liftSub_ren ρ σ) P,
          subst_ren ρ σ a, subst_ren ρ σ b, subst_ren ρ σ p, subst_ren ρ σ u]
  | .trunc A => congrArg ETerm.trunc (subst_ren ρ σ A)
  | .truncIn a => congrArg ETerm.truncIn (subst_ren ρ σ a)
  | .truncIsProp A => congrArg ETerm.truncIsProp (subst_ren ρ σ A)
  | .truncElim A B w f t => by
      dsimp only [ren, subst]
      rw [subst_ren ρ σ A, subst_ren ρ σ B, subst_ren ρ σ w, subst_ren ρ σ f, subst_ren ρ σ t]

theorem ren_liftSub (σ : Nat → Nat) (ρ : Nat → ETerm) :
    ∀ x, ren (liftRen σ) (liftSub ρ x) = liftSub (fun y => ren σ (ρ y)) x
  | 0     => rfl
  | n + 1 => by
      dsimp only [liftSub, shift]
      rw [ren_comp, ren_comp]
      exact ren_ext (fun _ => rfl) (ρ n)

theorem ren_subst (σ : Nat → Nat) (ρ : Nat → ETerm) :
    ∀ t, ren σ (subst ρ t) = subst (fun x => ren σ (ρ x)) t
  | .var _ | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .eps _ | .epsExists _ | .indTy _ | .indCtor _ => rfl
  | .ElU A => congrArg ETerm.ElU (ren_subst σ ρ A)
  | .El p => congrArg ETerm.El (ren_subst σ ρ p)
  | .pi A B => by
      dsimp only [ren, subst]
      rw [ren_subst σ ρ A, ren_subst (liftRen σ) (liftSub ρ) B, subst_ext (ren_liftSub σ ρ) B]
  | .lam A b => by
      dsimp only [ren, subst]
      rw [ren_subst σ ρ A, ren_subst (liftRen σ) (liftSub ρ) b, subst_ext (ren_liftSub σ ρ) b]
  | .app f a => congrArg₂ ETerm.app (ren_subst σ ρ f) (ren_subst σ ρ a)
  | .sigma A B => by
      dsimp only [ren, subst]
      rw [ren_subst σ ρ A, ren_subst (liftRen σ) (liftSub ρ) B, subst_ext (ren_liftSub σ ρ) B]
  | .pair a b => congrArg₂ ETerm.pair (ren_subst σ ρ a) (ren_subst σ ρ b)
  | .fst p => congrArg ETerm.fst (ren_subst σ ρ p)
  | .snd p => congrArg ETerm.snd (ren_subst σ ρ p)
  | .path A a b => congrArg₃ ETerm.path (ren_subst σ ρ A) (ren_subst σ ρ a) (ren_subst σ ρ b)
  | .refl A a => congrArg₂ ETerm.refl (ren_subst σ ρ A) (ren_subst σ ρ a)
  | .transport A P a b p u => by
      dsimp only [ren, subst]
      rw [ren_subst σ ρ A, ren_subst (liftRen σ) (liftSub ρ) P, subst_ext (ren_liftSub σ ρ) P,
          ren_subst σ ρ a, ren_subst σ ρ b, ren_subst σ ρ p, ren_subst σ ρ u]
  | .trunc A => congrArg ETerm.trunc (ren_subst σ ρ A)
  | .truncIn a => congrArg ETerm.truncIn (ren_subst σ ρ a)
  | .truncIsProp A => congrArg ETerm.truncIsProp (ren_subst σ ρ A)
  | .truncElim A B w f t => by
      dsimp only [ren, subst]
      rw [ren_subst σ ρ A, ren_subst σ ρ B, ren_subst σ ρ w, ren_subst σ ρ f, ren_subst σ ρ t]

theorem ren_shift (σ : Nat → Nat) (t : ETerm) :
    ren (liftRen σ) (shift t) = shift (ren σ t) := by
  dsimp only [shift]
  rw [ren_comp, ren_comp]
  exact ren_ext (fun _ => rfl) t

theorem ren_subst0 (σ : Nat → Nat) (a t : ETerm) :
    ren σ (subst0 a t) = subst0 (ren σ a) (ren (liftRen σ) t) := by
  dsimp only [subst0]
  rw [ren_subst, subst_ren]
  apply subst_ext
  intro x
  cases x <;> rfl

/-! ### Key Derived Type Macros (`EpsTy`, `isPropTy`) -/

/-- The type of global Hilbert choice at universe level `ℓ`:
    `∀ (A : U ℓ), ∥ ElU A ∥₁ → ElU A`. -/
def EpsTy (ℓ : Nat) : ETerm :=
  .pi (.U ℓ) (.pi (.trunc (.ElU (.var 0))) (.ElU (.var 1)))

/-- The proposition-hood witness type `IsProp B := ∀ (x y : B), Path B x y`. -/
def isPropTy (B : ETerm) : ETerm :=
  .pi B (.pi (shift B) (.path (shift (shift B)) (.var 1) (.var 0)))

theorem ren_epsTy (σ : Nat → Nat) (ℓ : Nat) : ren σ (EpsTy ℓ) = EpsTy ℓ := rfl

theorem shift_epsTy (ℓ : Nat) : shift (EpsTy ℓ) = EpsTy ℓ := rfl

theorem ren_isPropTy (σ : Nat → Nat) (B : ETerm) :
    ren σ (isPropTy B) = isPropTy (ren σ B) := by
  dsimp only [isPropTy, ren]
  rw [ren_shift σ B, ren_shift (liftRen σ) (shift B), ren_shift σ B]
  rfl

/-! ### Context Lookup, Scoping (`allVarsBelow`, `WfScopeCtx`), and `epsFree` -/

def lookup : ECtx → Nat → Option ETerm
  | [], _      => none
  | A :: _, 0  => some (shift A)
  | _ :: Γ, n + 1 => (lookup Γ n).map shift

theorem lookup_lt_length : ∀ {Γ : ECtx} {x : Nat} {A : ETerm},
    lookup Γ x = some A → x < Γ.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: Γ, n + 1, A, h => by
      dsimp only [lookup] at h
      cases hlook : lookup Γ n with
      | none => rw [hlook] at h; cases h
      | some A' => exact Nat.succ_lt_succ (lookup_lt_length hlook)

theorem lookup_append_left : ∀ {Γ Δ : ECtx} {x : Nat} {A : ETerm},
    lookup Γ x = some A → lookup (Γ ++ Δ) x = some A
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, h => h
  | _ :: Γ, Δ, n + 1, A, h => by
      dsimp only [List.cons_append, lookup] at h ⊢
      cases hlook : lookup Γ n with
      | none => rw [hlook] at h; cases h
      | some A' =>
        rw [hlook] at h
        rw [lookup_append_left (Δ := Δ) hlook]
        exact h

/-- `epsFree t` asserts that `t` contains no occurrence of the global `eps` constant. -/
def epsFree : ETerm → Prop
  | .var _ | .type _ | .U _ | .omega | .uBool | .btrue | .bfalse
  | .epsExists _ | .indTy _ | .indCtor _ => True
  | .eps _                     => False
  | .ElU A | .El A | .fst A | .snd A | .trunc A | .truncIn A | .truncIsProp A => epsFree A
  | .pi A B | .lam A B | .app A B | .sigma A B | .pair A B | .refl A B =>
      epsFree A ∧ epsFree B
  | .path A a b                => epsFree A ∧ epsFree a ∧ epsFree b
  | .transport A P a b p u     =>
      epsFree A ∧ epsFree P ∧ epsFree a ∧ epsFree b ∧ epsFree p ∧ epsFree u
  | .truncElim A B w f t       =>
      epsFree A ∧ epsFree B ∧ epsFree w ∧ epsFree f ∧ epsFree t

def ctxEpsFree : ECtx → Prop
  | []     => True
  | A :: Γ => epsFree A ∧ ctxEpsFree Γ

def sigEpsFree (S : Sig) : Prop :=
  ∀ d ∈ S, epsFree d.ctorType

theorem epsFree_epsTy (ℓ : Nat) : epsFree (EpsTy ℓ) :=
  ⟨trivial, trivial, trivial⟩

theorem epsFree_ren : ∀ {t : ETerm} {σ : Nat → Nat}, epsFree t → epsFree (ren σ t) := by
  intro t
  induction t with
  | var _ | type _ | U _ | omega | uBool | btrue | bfalse
  | epsExists _ | indTy _ | indCtor _ => intro _ _; trivial
  | eps _ => intro _ h; exact h
  | ElU _ ih | El _ ih | fst _ ih | snd _ ih | trunc _ ih | truncIn _ ih | truncIsProp _ ih =>
      intro _ h; exact ih h
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2
  | sigma _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
      intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | path _ _ _ ih1 ih2 ih3 =>
      intro _ ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3, ih4 h4, ih5 h5, ih6 h6⟩
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ ⟨h1, h2, h3, h4, h5⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3, ih4 h4, ih5 h5⟩

theorem epsFree_shift {t : ETerm} (h : epsFree t) : epsFree (shift t) := epsFree_ren h

theorem epsFree_isPropTy {B : ETerm} (h : epsFree B) : epsFree (isPropTy B) :=
  ⟨h, epsFree_shift h, epsFree_shift (epsFree_shift h), trivial, trivial⟩

theorem epsFree_subst :
    ∀ {t : ETerm} {σ : Nat → ETerm}, (∀ x, epsFree (σ x)) → epsFree t → epsFree (subst σ t) := by
  intro t
  induction t with
  | var x => intro _ hσ _; exact hσ x
  | type _ | U _ | omega | uBool | btrue | bfalse
  | epsExists _ | indTy _ | indCtor _ => intro _ _ _; trivial
  | eps _ => intro _ _ h; exact h
  | ElU _ ih | El _ ih | fst _ ih | snd _ ih | trunc _ ih | truncIn _ ih | truncIsProp _ ih =>
      intro _ hσ h; exact ih hσ h
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 =>
      intro _ hσ ⟨h1, h2⟩
      exact ⟨ih1 hσ h1, ih2 (fun | 0 => trivial | n + 1 => epsFree_shift (hσ n)) h2⟩
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
      intro _ hσ ⟨h1, h2⟩; exact ⟨ih1 hσ h1, ih2 hσ h2⟩
  | path _ _ _ ih1 ih2 ih3 =>
      intro _ hσ ⟨h1, h2, h3⟩; exact ⟨ih1 hσ h1, ih2 hσ h2, ih3 hσ h3⟩
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ hσ ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨ih1 hσ h1, ih2 (fun | 0 => trivial | n + 1 => epsFree_shift (hσ n)) h2,
             ih3 hσ h3, ih4 hσ h4, ih5 hσ h5, ih6 hσ h6⟩
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ hσ ⟨h1, h2, h3, h4, h5⟩
      exact ⟨ih1 hσ h1, ih2 hσ h2, ih3 hσ h3, ih4 hσ h4, ih5 hσ h5⟩

theorem epsFree_subst0 {a t : ETerm} (ha : epsFree a) (ht : epsFree t) :
    epsFree (subst0 a t) :=
  epsFree_subst (fun | 0 => ha | _ + 1 => trivial) ht

theorem epsFree_lookup : ∀ {Γ : ECtx} {x : Nat} {A : ETerm},
    ctxEpsFree Γ → lookup Γ x = some A → epsFree A
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, ⟨hA, _⟩, h => by cases h; exact epsFree_shift hA
  | _ :: Γ, n + 1, A, ⟨_, hΓ⟩, h => by
      dsimp only [lookup] at h
      cases hlook : lookup Γ n with
      | none => rw [hlook] at h; cases h
      | some A' =>
        rw [hlook] at h; cases h
        exact epsFree_shift (epsFree_lookup hΓ hlook)

/-- `allVarsBelow d t` asserts that every free de Bruijn variable in `t` is `< d`. -/
def allVarsBelow : Nat → ETerm → Prop
  | d, .var x => x < d
  | _, .type _ | _, .U _ | _, .omega | _, .uBool | _, .btrue | _, .bfalse
  | _, .eps _ | _, .epsExists _ | _, .indTy _ | _, .indCtor _ => True
  | d, .ElU A | d, .El A | d, .fst A | d, .snd A
  | d, .trunc A | d, .truncIn A | d, .truncIsProp A => allVarsBelow d A
  | d, .pi A B | d, .lam A B | d, .sigma A B =>
      allVarsBelow d A ∧ allVarsBelow (d + 1) B
  | d, .app f a | d, .pair f a | d, .refl f a =>
      allVarsBelow d f ∧ allVarsBelow d a
  | d, .path A a b => allVarsBelow d A ∧ allVarsBelow d a ∧ allVarsBelow d b
  | d, .transport A P a b p u =>
      allVarsBelow d A ∧ allVarsBelow (d + 1) P ∧
      allVarsBelow d a ∧ allVarsBelow d b ∧ allVarsBelow d p ∧ allVarsBelow d u
  | d, .truncElim A B w f t =>
      allVarsBelow d A ∧ allVarsBelow d B ∧ allVarsBelow d w ∧
      allVarsBelow d f ∧ allVarsBelow d t

def WfScopeCtx : ECtx → Prop
  | []     => True
  | A :: Γ => allVarsBelow Γ.length A ∧ WfScopeCtx Γ

theorem allVarsBelow_epsTy (d ℓ : Nat) : allVarsBelow d (EpsTy ℓ) :=
  ⟨trivial, Nat.zero_lt_succ _, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩

theorem allVarsBelow_ren :
    ∀ {t : ETerm} {d₁ d₂ : Nat} {σ : Nat → Nat},
      (∀ x, x < d₁ → σ x < d₂) → allVarsBelow d₁ t → allVarsBelow d₂ (ren σ t) := by
  intro t
  induction t with
  | var x => intro _ _ _ hσ hx; exact hσ x hx
  | type _ | U _ | omega | uBool | btrue | bfalse
  | eps _ | epsExists _ | indTy _ | indCtor _ => intro _ _ _ _ _; trivial
  | ElU _ ih | El _ ih | fst _ ih | snd _ ih
  | trunc _ ih | truncIn _ ih | truncIsProp _ ih =>
      intro _ _ _ hσ h; exact ih hσ h
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 =>
      intro _ _ _ hσ ⟨h1, h2⟩
      exact ⟨ih1 hσ h1,
             ih2 (fun
               | 0, _ => Nat.zero_lt_succ _
               | n + 1, hn => Nat.succ_lt_succ (hσ n (Nat.lt_of_succ_lt_succ hn))) h2⟩
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
      intro _ _ _ hσ ⟨h1, h2⟩; exact ⟨ih1 hσ h1, ih2 hσ h2⟩
  | path _ _ _ ih1 ih2 ih3 =>
      intro _ _ _ hσ ⟨h1, h2, h3⟩; exact ⟨ih1 hσ h1, ih2 hσ h2, ih3 hσ h3⟩
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ _ hσ ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨ih1 hσ h1,
             ih2 (fun
               | 0, _ => Nat.zero_lt_succ _
               | n + 1, hn => Nat.succ_lt_succ (hσ n (Nat.lt_of_succ_lt_succ hn))) h2,
             ih3 hσ h3, ih4 hσ h4, ih5 hσ h5, ih6 hσ h6⟩
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ _ _ hσ ⟨h1, h2, h3, h4, h5⟩
      exact ⟨ih1 hσ h1, ih2 hσ h2, ih3 hσ h3, ih4 hσ h4, ih5 hσ h5⟩

theorem allVarsBelow_shift {d : Nat} {t : ETerm} (h : allVarsBelow d t) :
    allVarsBelow (d + 1) (shift t) :=
  allVarsBelow_ren (fun _ hx => Nat.succ_lt_succ hx) h

theorem allVarsBelow_isPropTy {d : Nat} {B : ETerm} (h : allVarsBelow d B) :
    allVarsBelow d (isPropTy B) :=
  ⟨h, allVarsBelow_shift h, allVarsBelow_shift (allVarsBelow_shift h),
   Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _⟩

theorem allVarsBelow_subst :
    ∀ {t : ETerm} {d₁ d₂ : Nat} {σ : Nat → ETerm},
      (∀ x, x < d₁ → allVarsBelow d₂ (σ x)) → allVarsBelow d₁ t → allVarsBelow d₂ (subst σ t) := by
  intro t
  induction t with
  | var x => intro _ _ _ hσ hx; exact hσ x hx
  | type _ | U _ | omega | uBool | btrue | bfalse
  | eps _ | epsExists _ | indTy _ | indCtor _ => intro _ _ _ _ _; trivial
  | ElU _ ih | El _ ih | fst _ ih | snd _ ih
  | trunc _ ih | truncIn _ ih | truncIsProp _ ih =>
      intro _ _ _ hσ h; exact ih hσ h
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 =>
      intro _ _ _ hσ ⟨h1, h2⟩
      exact ⟨ih1 hσ h1,
             ih2 (fun
               | 0, _ => Nat.zero_lt_succ _
               | n + 1, hn => allVarsBelow_shift (hσ n (Nat.lt_of_succ_lt_succ hn))) h2⟩
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
      intro _ _ _ hσ ⟨h1, h2⟩; exact ⟨ih1 hσ h1, ih2 hσ h2⟩
  | path _ _ _ ih1 ih2 ih3 =>
      intro _ _ _ hσ ⟨h1, h2, h3⟩; exact ⟨ih1 hσ h1, ih2 hσ h2, ih3 hσ h3⟩
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ _ _ hσ ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨ih1 hσ h1,
             ih2 (fun
               | 0, _ => Nat.zero_lt_succ _
               | n + 1, hn => allVarsBelow_shift (hσ n (Nat.lt_of_succ_lt_succ hn))) h2,
             ih3 hσ h3, ih4 hσ h4, ih5 hσ h5, ih6 hσ h6⟩
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ _ _ hσ ⟨h1, h2, h3, h4, h5⟩
      exact ⟨ih1 hσ h1, ih2 hσ h2, ih3 hσ h3, ih4 hσ h4, ih5 hσ h5⟩

theorem allVarsBelow_subst0 {d : Nat} {a t : ETerm}
    (ha : allVarsBelow d a) (ht : allVarsBelow (d + 1) t) :
    allVarsBelow d (subst0 a t) :=
  allVarsBelow_subst (fun
    | 0, _ => ha
    | _ + 1, hn => Nat.lt_of_succ_lt_succ hn) ht

theorem allVarsBelow_lookup : ∀ {Γ : ECtx} {x : Nat} {A : ETerm},
    WfScopeCtx Γ → lookup Γ x = some A → allVarsBelow Γ.length A
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, ⟨hA, _⟩, h => by cases h; exact allVarsBelow_shift hA
  | _ :: Γ, n + 1, A, ⟨_, hΓ⟩, h => by
      dsimp only [lookup] at h
      cases hlook : lookup Γ n with
      | none => rw [hlook] at h; cases h
      | some A' =>
        rw [hlook] at h; cases h
        exact allVarsBelow_shift (allVarsBelow_lookup hΓ hlook)

theorem ren_eq_of_allVarsBelow :
    ∀ {t : ETerm} {d : Nat} {σ₁ σ₂ : Nat → Nat},
      (∀ x, x < d → σ₁ x = σ₂ x) → allVarsBelow d t → ren σ₁ t = ren σ₂ t := by
  intro t
  induction t with
  | var x => intro _ _ _ h hx; exact congrArg ETerm.var (h x hx)
  | type _ | U _ | omega | uBool | btrue | bfalse
  | eps _ | epsExists _ | indTy _ | indCtor _ => intro _ _ _ _ _; rfl
  | ElU _ ih => intro _ _ _ h ht; exact congrArg ETerm.ElU (ih h ht)
  | El _ ih => intro _ _ _ h ht; exact congrArg ETerm.El (ih h ht)
  | fst _ ih => intro _ _ _ h ht; exact congrArg ETerm.fst (ih h ht)
  | snd _ ih => intro _ _ _ h ht; exact congrArg ETerm.snd (ih h ht)
  | trunc _ ih => intro _ _ _ h ht; exact congrArg ETerm.trunc (ih h ht)
  | truncIn _ ih => intro _ _ _ h ht; exact congrArg ETerm.truncIn (ih h ht)
  | truncIsProp _ ih => intro _ _ _ h ht; exact congrArg ETerm.truncIsProp (ih h ht)
  | pi _ _ ih1 ih2 =>
      intro _ _ _ h ⟨h1, h2⟩
      exact congrArg₂ ETerm.pi (ih1 h h1)
        (ih2 (fun | 0, _ => rfl | n + 1, hn => congrArg (· + 1) (h n (Nat.lt_of_succ_lt_succ hn))) h2)
  | lam _ _ ih1 ih2 =>
      intro _ _ _ h ⟨h1, h2⟩
      exact congrArg₂ ETerm.lam (ih1 h h1)
        (ih2 (fun | 0, _ => rfl | n + 1, hn => congrArg (· + 1) (h n (Nat.lt_of_succ_lt_succ hn))) h2)
  | sigma _ _ ih1 ih2 =>
      intro _ _ _ h ⟨h1, h2⟩
      exact congrArg₂ ETerm.sigma (ih1 h h1)
        (ih2 (fun | 0, _ => rfl | n + 1, hn => congrArg (· + 1) (h n (Nat.lt_of_succ_lt_succ hn))) h2)
  | app _ _ ih1 ih2 => intro _ _ _ h ⟨h1, h2⟩; exact congrArg₂ ETerm.app (ih1 h h1) (ih2 h h2)
  | pair _ _ ih1 ih2 => intro _ _ _ h ⟨h1, h2⟩; exact congrArg₂ ETerm.pair (ih1 h h1) (ih2 h h2)
  | refl _ _ ih1 ih2 => intro _ _ _ h ⟨h1, h2⟩; exact congrArg₂ ETerm.refl (ih1 h h1) (ih2 h h2)
  | path _ _ _ ih1 ih2 ih3 =>
      intro _ _ _ h ⟨h1, h2, h3⟩; exact congrArg₃ ETerm.path (ih1 h h1) (ih2 h h2) (ih3 h h3)
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro _ σ₁ σ₂ h ⟨h1, h2, h3, h4, h5, h6⟩
      dsimp only [ren]
      rw [ih1 h h1,
          ih2 (σ₁ := liftRen σ₁) (σ₂ := liftRen σ₂)
            (fun | 0, _ => rfl | n + 1, hn => congrArg (· + 1) (h n (Nat.lt_of_succ_lt_succ hn))) h2,
          ih3 h h3, ih4 h h4, ih5 h h5, ih6 h h6]
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro _ _ _ h ⟨h1, h2, h3, h4, h5⟩
      dsimp only [ren]
      rw [ih1 h h1, ih2 h h2, ih3 h h3, ih4 h h4, ih5 h h5]

theorem ren_closed {σ : Nat → Nat} {t : ETerm} (ht : allVarsBelow 0 t) : ren σ t = t :=
  (ren_eq_of_allVarsBelow (σ₁ := σ) (σ₂ := id) (fun _ hx => False.elim (Nat.not_lt_zero _ hx)) ht).trans (ren_id t)

/-! ## 2. Typing (`Deriv`) and Conversion (`ConvE`) Judgments in `Type` -/

mutual
  inductive Deriv (S : Sig) (allowEps : Bool) : ECtx → ETerm → ETerm → Type where
    | var {Γ x A} :
        lookup Γ x = some A →
        Deriv S allowEps Γ (.var x) A
    | type {Γ u} :
        Deriv S allowEps Γ (.type u) (.type (u + 1))
    | U {Γ ℓ} :
        Deriv S allowEps Γ (.U ℓ) (.type (ℓ + 1))
    | ElU {Γ A ℓ} :
        Deriv S allowEps Γ A (.U ℓ) →
        Deriv S allowEps Γ (.ElU A) (.type ℓ)
    | omega {Γ} :
        Deriv S allowEps Γ .omega (.type 0)
    | El {Γ p} :
        Deriv S allowEps Γ p .omega →
        Deriv S allowEps Γ (.El p) (.type 0)
    | uBool {Γ} :
        Deriv S allowEps Γ .uBool (.U 0)
    | btrue {Γ} :
        Deriv S allowEps Γ .btrue (.ElU .uBool)
    | bfalse {Γ} :
        Deriv S allowEps Γ .bfalse (.ElU .uBool)
    | pi {Γ A B u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ (.pi A B) (.type (max u v))
    | lam {Γ A B b u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps (A :: Γ) b B →
        Deriv S allowEps Γ (.lam A b) (.pi A B)
    | app {Γ A B f a u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ f (.pi A B) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ (.app f a) (subst0 a B)
    | sigma {Γ A B u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ (.sigma A B) (.type (max u v))
    | pair {Γ A B a b u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ b (subst0 a B) →
        Deriv S allowEps Γ (.pair a b) (.sigma A B)
    | fst {Γ A B p u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ p (.sigma A B) →
        Deriv S allowEps Γ (.fst p) A
    | snd {Γ A B p u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ p (.sigma A B) →
        Deriv S allowEps Γ (.snd p) (subst0 (.fst p) B)
    | path {Γ A a b u} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ b A →
        Deriv S allowEps Γ (.path A a b) (.type u)
    | refl {Γ A a u} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ (.refl A a) (.path A a a)
    | transport {Γ A P a b p u_t u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) P (.type v) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ b A →
        Deriv S allowEps Γ p (.path A a b) →
        Deriv S allowEps Γ u_t (subst0 a P) →
        Deriv S allowEps Γ (.transport A P a b p u_t) (subst0 b P)
    | trunc {Γ A u} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps Γ (.trunc A) (.type u)
    | truncIn {Γ A a u} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ (.truncIn a) (.trunc A)
    | truncIsProp {Γ A u} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps Γ (.truncIsProp A) (isPropTy (.trunc A))
    | truncElim {Γ A B w f t u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps Γ B (.type v) →
        Deriv S allowEps Γ w (isPropTy B) →
        Deriv S allowEps Γ f (.pi A (shift B)) →
        Deriv S allowEps Γ t (.trunc A) →
        Deriv S allowEps Γ (.truncElim A B w f t) B
    | eps {Γ ℓ} :
        allowEps = true →
        Deriv S allowEps Γ (.eps ℓ) (EpsTy ℓ)
    | epsExists {Γ ℓ} :
        Deriv S allowEps Γ (.epsExists ℓ) (.trunc (EpsTy ℓ))
    | indTy {Γ} (d : IndDecl) :
        d ∈ S →
        Deriv S allowEps Γ (.indTy d.name) (.type d.level)
    | indCtor {Γ} (d : IndDecl) :
        d ∈ S →
        Deriv S allowEps [] d.ctorType (.type d.level) →
        Deriv S allowEps Γ (.indCtor d.name) d.ctorType
    | conv {Γ t A B u} :
        Deriv S allowEps Γ t A →
        ConvE S allowEps Γ A B (.type u) →
        Deriv S allowEps Γ t B

  inductive ConvE (S : Sig) (allowEps : Bool) : ECtx → ETerm → ETerm → ETerm → Type where
    | refl {Γ t A} :
        Deriv S allowEps Γ t A →
        ConvE S allowEps Γ t t A
    | symm {Γ t u A} :
        ConvE S allowEps Γ t u A →
        ConvE S allowEps Γ u t A
    | trans {Γ t u v A} :
        ConvE S allowEps Γ t u A →
        ConvE S allowEps Γ u v A →
        ConvE S allowEps Γ t v A
    | conv_ty {Γ t u A B k} :
        ConvE S allowEps Γ t u A →
        ConvE S allowEps Γ A B (.type k) →
        ConvE S allowEps Γ t u B
    | beta_pi {Γ A B b a u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps (A :: Γ) b B →
        Deriv S allowEps Γ a A →
        ConvE S allowEps Γ (.app (.lam A b) a) (subst0 a b) (subst0 a B)
    | pi_eta {Γ A B f u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ f (.pi A B) →
        ConvE S allowEps Γ (.lam A (.app (shift f) (.var 0))) f (.pi A B)
    | beta_fst {Γ A B a b u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ b (subst0 a B) →
        ConvE S allowEps Γ (.fst (.pair a b)) a A
    | beta_snd {Γ A B a b u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ b (subst0 a B) →
        ConvE S allowEps Γ (.snd (.pair a b)) b (subst0 a B)
    | sigma_eta {Γ A B p u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        Deriv S allowEps Γ p (.sigma A B) →
        ConvE S allowEps Γ (.pair (.fst p) (.snd p)) p (.sigma A B)
    | beta_transport {Γ A P a u_t u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) P (.type v) →
        Deriv S allowEps Γ a A →
        Deriv S allowEps Γ u_t (subst0 a P) →
        ConvE S allowEps Γ (.transport A P a a (.refl A a) u_t) u_t (subst0 a P)
    | cong_pi {Γ A A' B B' u v} :
        ConvE S allowEps Γ A A' (.type u) →
        ConvE S allowEps (A :: Γ) B B' (.type v) →
        ConvE S allowEps Γ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_sigma {Γ A A' B B' u v} :
        ConvE S allowEps Γ A A' (.type u) →
        ConvE S allowEps (A :: Γ) B B' (.type v) →
        ConvE S allowEps Γ (.sigma A B) (.sigma A' B') (.type (max u v))
    | cong_ElU {Γ A A' ℓ} :
        ConvE S allowEps Γ A A' (.U ℓ) →
        ConvE S allowEps Γ (.ElU A) (.ElU A') (.type ℓ)
    | cong_path {Γ A A' a a' b b' u} :
        ConvE S allowEps Γ A A' (.type u) →
        ConvE S allowEps Γ a a' A →
        ConvE S allowEps Γ b b' A →
        ConvE S allowEps Γ (.path A a b) (.path A' a' b') (.type u)
    | cong_trunc {Γ A A' u} :
        ConvE S allowEps Γ A A' (.type u) →
        ConvE S allowEps Γ (.trunc A) (.trunc A') (.type u)
    | cong_app {Γ A B f f' a a' u v} :
        Deriv S allowEps Γ A (.type u) →
        Deriv S allowEps (A :: Γ) B (.type v) →
        ConvE S allowEps Γ f f' (.pi A B) →
        ConvE S allowEps Γ a a' A →
        ConvE S allowEps Γ (.app f a) (.app f' a') (subst0 a B)
end

/-- A signature `Σ` is well-formed under `allowEps` if every parameterless inductive
    declaration's constructor type is well-typed in the empty context under `allowEps`. -/
def WfSig (S : Sig) (allowEps : Bool) : Type :=
  ∀ d ∈ S, Deriv S allowEps [] d.ctorType (.type d.level)

/-- `EpsTy ℓ` is well-typed at `.type (ℓ + 1)` in any context, even without `eps`. -/
def epsTy_typed {S : Sig} {allowEps : Bool} {Γ : ECtx} (ℓ : Nat) :
    Deriv S allowEps Γ (EpsTy ℓ) (.type (ℓ + 1)) := by
  have h1 : Deriv S allowEps Γ (.U ℓ) (.type (ℓ + 1)) := .U
  have h2 : Deriv S allowEps (.U ℓ :: Γ) (.ElU (.var 0)) (.type ℓ) :=
    .ElU (.var rfl)
  have h3 : Deriv S allowEps (.U ℓ :: Γ) (.trunc (.ElU (.var 0))) (.type ℓ) :=
    .trunc h2
  have h4 : Deriv S allowEps (.trunc (.ElU (.var 0)) :: .U ℓ :: Γ) (.ElU (.var 1)) (.type ℓ) :=
    .ElU (.var rfl)
  have h5 : Deriv S allowEps (.U ℓ :: Γ)
      (.pi (.trunc (.ElU (.var 0))) (.ElU (.var 1))) (.type (max ℓ ℓ)) :=
    .pi h3 h4
  have hmax : max (ℓ + 1) (max ℓ ℓ) = ℓ + 1 := by
    rw [Nat.max_self]
    exact Nat.max_eq_left (Nat.le_succ ℓ)
  exact hmax ▸ (.pi h1 h5)

/-! ## 3. Scoping, `epsFree` Invariance, and Finite Universe Footprint -/

mutual
  theorem deriv_scoped {S : Sig} {allowEps : Bool} {Γ : ECtx} {t A : ETerm}
      (d : Deriv S allowEps Γ t A) (hΓ : WfScopeCtx Γ) :
      allVarsBelow Γ.length t ∧ allVarsBelow Γ.length A := by
    match d with
    | .var hlook =>
      exact ⟨lookup_lt_length hlook, allVarsBelow_lookup hΓ hlook⟩
    | .type | .U | .omega | .uBool | .btrue | .bfalse | .indTy _ _ =>
      exact ⟨trivial, trivial⟩
    | .epsExists =>
      exact ⟨trivial, allVarsBelow_epsTy _ _⟩
    | .eps _ =>
      exact ⟨trivial, allVarsBelow_epsTy _ _⟩
    | .ElU hA | .El hA | .trunc hA =>
      exact ⟨(deriv_scoped hA hΓ).1, trivial⟩
    | .pi hA hB | .sigma hA hB =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      exact ⟨⟨hAs, hBs⟩, trivial⟩
    | .lam hA hB hb =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hbs, _⟩ := deriv_scoped hb ⟨hAs, hΓ⟩
      exact ⟨⟨hAs, hbs⟩, ⟨hAs, hBs⟩⟩
    | .app hA hB hf ha =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hfs, _⟩ := deriv_scoped hf hΓ
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      exact ⟨⟨hfs, has⟩, allVarsBelow_subst0 has hBs⟩
    | .pair hA hB ha hb =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      have ⟨hbs, _⟩ := deriv_scoped hb hΓ
      exact ⟨⟨has, hbs⟩, ⟨hAs, hBs⟩⟩
    | .fst hA _ hp =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hps, _⟩ := deriv_scoped hp hΓ
      exact ⟨hps, hAs⟩
    | .snd hA hB hp =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hps, _⟩ := deriv_scoped hp hΓ
      exact ⟨hps, allVarsBelow_subst0 hps hBs⟩
    | .path hA ha hb =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      have ⟨hbs, _⟩ := deriv_scoped hb hΓ
      exact ⟨⟨hAs, has, hbs⟩, trivial⟩
    | .refl hA ha =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      exact ⟨⟨hAs, has⟩, ⟨hAs, has, has⟩⟩
    | .transport hA hP ha hb hp hu =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hPs, _⟩ := deriv_scoped hP ⟨hAs, hΓ⟩
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      have ⟨hbs, _⟩ := deriv_scoped hb hΓ
      have ⟨hps, _⟩ := deriv_scoped hp hΓ
      have ⟨hus, _⟩ := deriv_scoped hu hΓ
      exact ⟨⟨hAs, hPs, has, hbs, hps, hus⟩, allVarsBelow_subst0 hbs hPs⟩
    | .truncIn hA ha =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      exact ⟨has, hAs⟩
    | .truncIsProp hA =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      exact ⟨hAs, allVarsBelow_isPropTy hAs⟩
    | .truncElim hA hB hw hf ht =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB hΓ
      have ⟨hws, _⟩ := deriv_scoped hw hΓ
      have ⟨hfs, _⟩ := deriv_scoped hf hΓ
      have ⟨hts, _⟩ := deriv_scoped ht hΓ
      exact ⟨⟨hAs, hBs, hws, hfs, hts⟩, hBs⟩
    | .indCtor d _ hctor =>
      have ⟨hcs, _⟩ := deriv_scoped hctor trivial
      have hsub : allVarsBelow Γ.length d.ctorType :=
        (ren_closed hcs) ▸ allVarsBelow_ren (σ := id) (fun _ hx => False.elim (Nat.not_lt_zero _ hx)) hcs
      exact ⟨trivial, hsub⟩
    | .conv ht hAB =>
      have ⟨hts, _⟩ := deriv_scoped ht hΓ
      have ⟨_, hBs, _⟩ := conv_scoped hAB hΓ
      exact ⟨hts, hBs⟩

  theorem conv_scoped {S : Sig} {allowEps : Bool} {Γ : ECtx} {t u A : ETerm}
      (c : ConvE S allowEps Γ t u A) (hΓ : WfScopeCtx Γ) :
      allVarsBelow Γ.length t ∧ allVarsBelow Γ.length u ∧ allVarsBelow Γ.length A := by
    match c with
    | .refl ht =>
      have ⟨hts, hAs⟩ := deriv_scoped ht hΓ
      exact ⟨hts, hts, hAs⟩
    | .symm h =>
      have ⟨h1, h2, h3⟩ := conv_scoped h hΓ
      exact ⟨h2, h1, h3⟩
    | .trans h1 h2 =>
      have ⟨ht, _, hA⟩ := conv_scoped h1 hΓ
      have ⟨_, hv, _⟩ := conv_scoped h2 hΓ
      exact ⟨ht, hv, hA⟩
    | .conv_ty h1 hAB =>
      have ⟨ht, hu, _⟩ := conv_scoped h1 hΓ
      have ⟨_, hB, _⟩ := conv_scoped hAB hΓ
      exact ⟨ht, hu, hB⟩
    | .beta_pi hA hB hb ha =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hbs, _⟩ := deriv_scoped hb ⟨hAs, hΓ⟩
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      exact ⟨⟨⟨hAs, hbs⟩, has⟩, allVarsBelow_subst0 has hbs, allVarsBelow_subst0 has hBs⟩
    | .pi_eta hA hB hf =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hfs, _⟩ := deriv_scoped hf hΓ
      exact ⟨⟨hAs, allVarsBelow_shift hfs, Nat.zero_lt_succ _⟩, hfs, ⟨hAs, hBs⟩⟩
    | .beta_fst hA _ ha hb =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      have ⟨hbs, _⟩ := deriv_scoped hb hΓ
      exact ⟨⟨has, hbs⟩, has, hAs⟩
    | .beta_snd hA hB ha hb =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      have ⟨hbs, _⟩ := deriv_scoped hb hΓ
      exact ⟨⟨has, hbs⟩, hbs, allVarsBelow_subst0 has hBs⟩
    | .sigma_eta hA hB hp =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hps, _⟩ := deriv_scoped hp hΓ
      exact ⟨⟨hps, hps⟩, hps, ⟨hAs, hBs⟩⟩
    | .beta_transport hA hP ha hu =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hPs, _⟩ := deriv_scoped hP ⟨hAs, hΓ⟩
      have ⟨has, _⟩ := deriv_scoped ha hΓ
      have ⟨hus, _⟩ := deriv_scoped hu hΓ
      exact ⟨⟨hAs, hPs, has, has, ⟨hAs, has⟩, hus⟩, hus, allVarsBelow_subst0 has hPs⟩
    | .cong_pi hA hB | .cong_sigma hA hB =>
      have ⟨h1, h2, _⟩ := conv_scoped hA hΓ
      have ⟨h3, h4, _⟩ := conv_scoped hB ⟨h1, hΓ⟩
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, trivial⟩
    | .cong_ElU hA | .cong_trunc hA =>
      have ⟨h1, h2, _⟩ := conv_scoped hA hΓ
      exact ⟨h1, h2, trivial⟩
    | .cong_path hA ha hb =>
      have ⟨hA1, hA2, _⟩ := conv_scoped hA hΓ
      have ⟨ha1, ha2, _⟩ := conv_scoped ha hΓ
      have ⟨hb1, hb2, _⟩ := conv_scoped hb hΓ
      exact ⟨⟨hA1, ha1, hb1⟩, ⟨hA2, ha2, hb2⟩, trivial⟩
    | .cong_app hA hB hf ha =>
      have ⟨hAs, _⟩ := deriv_scoped hA hΓ
      have ⟨hBs, _⟩ := deriv_scoped hB ⟨hAs, hΓ⟩
      have ⟨hf1, hf2, _⟩ := conv_scoped hf hΓ
      have ⟨ha1, ha2, _⟩ := conv_scoped ha hΓ
      exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, allVarsBelow_subst0 ha1 hBs⟩
end

/- Every term and type derivable when `allowEps = false` (in an `eps`-free context)
   is syntactically `eps`-free! -/
mutual
  theorem deriv_false_epsFree {S : Sig} {Γ : ECtx} {t A : ETerm}
      (d : Deriv S false Γ t A) (hΓ : ctxEpsFree Γ) :
      epsFree t ∧ epsFree A := by
    match d with
    | .var hlook => exact ⟨trivial, epsFree_lookup hΓ hlook⟩
    | .type | .U | .omega | .uBool | .btrue | .bfalse | .indTy _ _ =>
      exact ⟨trivial, trivial⟩
    | .epsExists => exact ⟨trivial, epsFree_epsTy _⟩
    | .eps h => cases h
    | .ElU hA | .El hA | .trunc hA => exact ⟨(deriv_false_epsFree hA hΓ).1, trivial⟩
    | .pi hA hB | .sigma hA hB =>
      have ⟨hAf, _⟩ := deriv_false_epsFree hA hΓ
      have ⟨hBf, _⟩ := deriv_false_epsFree hB ⟨hAf, hΓ⟩
      exact ⟨⟨hAf, hBf⟩, trivial⟩
    | .lam hA hB hb =>
      have ⟨hAf, _⟩ := deriv_false_epsFree hA hΓ
      have ⟨hBf, _⟩ := deriv_false_epsFree hB ⟨hAf, hΓ⟩
      have ⟨hbf, _⟩ := deriv_false_epsFree hb ⟨hAf, hΓ⟩
      exact ⟨⟨hAf, hbf⟩, ⟨hAf, hBf⟩⟩
    | .app hA hB hf ha =>
      have ⟨hAf, _⟩ := deriv_false_epsFree hA hΓ
      have ⟨hBf, _⟩ := deriv_false_epsFree hB ⟨hAf, hΓ⟩
      have ⟨hff, _⟩ := deriv_false_epsFree hf hΓ
      have ⟨haf, _⟩ := deriv_false_epsFree ha hΓ
      exact ⟨⟨hff, haf⟩, epsFree_subst0 haf hBf⟩
    | .pair hA hB ha hb =>
      have ⟨hAf, _⟩ := deriv_false_epsFree hA hΓ
      have ⟨hBf, _⟩ := deriv_false_epsFree hB ⟨hAf, hΓ⟩
      have ⟨haf, _⟩ := deriv_false_epsFree ha hΓ
      have ⟨hbf, _⟩ := deriv_false_epsFree hb hΓ
      exact ⟨⟨haf, hbf⟩, ⟨hAf, hBf⟩⟩
    | .fst hA _ hp =>
      exact ⟨(deriv_false_epsFree hp hΓ).1, (deriv_false_epsFree hA hΓ).1⟩
    | .snd hA hB hp =>
      have ⟨hAf, _⟩ := deriv_false_epsFree hA hΓ
      have ⟨hBf, _⟩ := deriv_false_epsFree hB ⟨hAf, hΓ⟩
      have ⟨hpf, _⟩ := deriv_false_epsFree hp hΓ
      exact ⟨hpf, epsFree_subst0 hpf hBf⟩
    | .path hA ha hb =>
      exact ⟨⟨(deriv_false_epsFree hA hΓ).1, (deriv_false_epsFree ha hΓ).1,
              (deriv_false_epsFree hb hΓ).1⟩, trivial⟩
    | .refl hA ha =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have haf := (deriv_false_epsFree ha hΓ).1
      exact ⟨⟨hAf, haf⟩, ⟨hAf, haf, haf⟩⟩
    | .transport hA hP ha hb hp hu =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hPf := (deriv_false_epsFree hP ⟨hAf, hΓ⟩).1
      have haf := (deriv_false_epsFree ha hΓ).1
      have hbf := (deriv_false_epsFree hb hΓ).1
      have hpf := (deriv_false_epsFree hp hΓ).1
      have huf := (deriv_false_epsFree hu hΓ).1
      exact ⟨⟨hAf, hPf, haf, hbf, hpf, huf⟩, epsFree_subst0 hbf hPf⟩
    | .truncIn hA ha =>
      exact ⟨(deriv_false_epsFree ha hΓ).1, (deriv_false_epsFree hA hΓ).1⟩
    | .truncIsProp hA =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      exact ⟨hAf, epsFree_isPropTy hAf⟩
    | .truncElim hA hB hw hf ht =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hBf := (deriv_false_epsFree hB hΓ).1
      have hwf := (deriv_false_epsFree hw hΓ).1
      have hff := (deriv_false_epsFree hf hΓ).1
      have htf := (deriv_false_epsFree ht hΓ).1
      exact ⟨⟨hAf, hBf, hwf, hff, htf⟩, hBf⟩
    | .indCtor _ _ hctor =>
      exact ⟨trivial, (deriv_false_epsFree hctor trivial).1⟩
    | .conv ht hAB =>
      exact ⟨(deriv_false_epsFree ht hΓ).1, (conv_false_epsFree hAB hΓ).2.1⟩

  theorem conv_false_epsFree {S : Sig} {Γ : ECtx} {t u A : ETerm}
      (c : ConvE S false Γ t u A) (hΓ : ctxEpsFree Γ) :
      epsFree t ∧ epsFree u ∧ epsFree A := by
    match c with
    | .refl ht =>
      have ⟨h1, h2⟩ := deriv_false_epsFree ht hΓ; exact ⟨h1, h1, h2⟩
    | .symm h =>
      have ⟨h1, h2, h3⟩ := conv_false_epsFree h hΓ; exact ⟨h2, h1, h3⟩
    | .trans h1 h2 =>
      have ⟨ht, _, hA⟩ := conv_false_epsFree h1 hΓ
      have ⟨_, hv, _⟩ := conv_false_epsFree h2 hΓ
      exact ⟨ht, hv, hA⟩
    | .conv_ty h1 hAB =>
      have ⟨ht, hu, _⟩ := conv_false_epsFree h1 hΓ
      have ⟨_, hB, _⟩ := conv_false_epsFree hAB hΓ
      exact ⟨ht, hu, hB⟩
    | .beta_pi hA hB hb ha =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hBf := (deriv_false_epsFree hB ⟨hAf, hΓ⟩).1
      have hbf := (deriv_false_epsFree hb ⟨hAf, hΓ⟩).1
      have haf := (deriv_false_epsFree ha hΓ).1
      exact ⟨⟨⟨hAf, hbf⟩, haf⟩, epsFree_subst0 haf hbf, epsFree_subst0 haf hBf⟩
    | .pi_eta hA hB hf =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hBf := (deriv_false_epsFree hB ⟨hAf, hΓ⟩).1
      have hff := (deriv_false_epsFree hf hΓ).1
      exact ⟨⟨hAf, epsFree_shift hff, trivial⟩, hff, ⟨hAf, hBf⟩⟩
    | .beta_fst hA _ ha hb =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have haf := (deriv_false_epsFree ha hΓ).1
      have hbf := (deriv_false_epsFree hb hΓ).1
      exact ⟨⟨haf, hbf⟩, haf, hAf⟩
    | .beta_snd hA hB ha hb =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hBf := (deriv_false_epsFree hB ⟨hAf, hΓ⟩).1
      have haf := (deriv_false_epsFree ha hΓ).1
      have hbf := (deriv_false_epsFree hb hΓ).1
      exact ⟨⟨haf, hbf⟩, hbf, epsFree_subst0 haf hBf⟩
    | .sigma_eta hA hB hp =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hBf := (deriv_false_epsFree hB ⟨hAf, hΓ⟩).1
      have hpf := (deriv_false_epsFree hp hΓ).1
      exact ⟨⟨hpf, hpf⟩, hpf, ⟨hAf, hBf⟩⟩
    | .beta_transport hA hP ha hu =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hPf := (deriv_false_epsFree hP ⟨hAf, hΓ⟩).1
      have haf := (deriv_false_epsFree ha hΓ).1
      have huf := (deriv_false_epsFree hu hΓ).1
      exact ⟨⟨hAf, hPf, haf, haf, ⟨hAf, haf⟩, huf⟩, huf, epsFree_subst0 haf hPf⟩
    | .cong_pi hA hB | .cong_sigma hA hB =>
      have ⟨h1, h2, _⟩ := conv_false_epsFree hA hΓ
      have ⟨h3, h4, _⟩ := conv_false_epsFree hB ⟨h1, hΓ⟩
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, trivial⟩
    | .cong_ElU hA | .cong_trunc hA =>
      have ⟨h1, h2, _⟩ := conv_false_epsFree hA hΓ
      exact ⟨h1, h2, trivial⟩
    | .cong_path hA ha hb =>
      have ⟨hA1, hA2, _⟩ := conv_false_epsFree hA hΓ
      have ⟨ha1, ha2, _⟩ := conv_false_epsFree ha hΓ
      have ⟨hb1, hb2, _⟩ := conv_false_epsFree hb hΓ
      exact ⟨⟨hA1, ha1, hb1⟩, ⟨hA2, ha2, hb2⟩, trivial⟩
    | .cong_app hA hB hf ha =>
      have hAf := (deriv_false_epsFree hA hΓ).1
      have hBf := (deriv_false_epsFree hB ⟨hAf, hΓ⟩).1
      have ⟨hf1, hf2, _⟩ := conv_false_epsFree hf hΓ
      have ⟨ha1, ha2, _⟩ := conv_false_epsFree ha hΓ
      exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, epsFree_subst0 ha1 hBf⟩
end

theorem wfSig_false_implies_sigEpsFree {S : Sig} (hSig : WfSig S false) : sigEpsFree S :=
  fun d hd => (deriv_false_epsFree (hSig d hd) trivial).1

/- Computes the exact finite list of universe levels at which `.eps ℓ` is used
   anywhere in a derivation tree (or its conversion subderivations). -/
mutual
  def derivEpsLevels {S : Sig} {allowEps : Bool} {Γ : ECtx} {t A : ETerm} :
      Deriv S allowEps Γ t A → List Nat
    | .var _ | .type | .U | .omega | .uBool | .btrue | .bfalse
    | .epsExists | .indTy _ _ => []
    | .eps (ℓ := ℓ) _ => [ℓ]
    | .ElU h | .El h | .trunc h | .truncIsProp h => derivEpsLevels h
    | .pi h1 h2 | .sigma h1 h2 | .refl h1 h2 | .truncIn h1 h2 =>
        derivEpsLevels h1 ++ derivEpsLevels h2
    | .lam h1 h2 h3 | .fst h1 h2 h3 | .snd h1 h2 h3 | .path h1 h2 h3 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ derivEpsLevels h3
    | .app h1 h2 h3 h4 | .pair h1 h2 h3 h4 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ derivEpsLevels h3 ++ derivEpsLevels h4
    | .transport h1 h2 h3 h4 h5 h6 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ derivEpsLevels h3 ++
        derivEpsLevels h4 ++ derivEpsLevels h5 ++ derivEpsLevels h6
    | .truncElim h1 h2 h3 h4 h5 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ derivEpsLevels h3 ++
        derivEpsLevels h4 ++ derivEpsLevels h5
    | .indCtor _ _ h => derivEpsLevels h
    | .conv h c => derivEpsLevels h ++ convEpsLevels c

  def convEpsLevels {S : Sig} {allowEps : Bool} {Γ : ECtx} {t u A : ETerm} :
      ConvE S allowEps Γ t u A → List Nat
    | .refl h => derivEpsLevels h
    | .symm c => convEpsLevels c
    | .trans c1 c2 | .conv_ty c1 c2 | .cong_pi c1 c2 | .cong_sigma c1 c2 =>
        convEpsLevels c1 ++ convEpsLevels c2
    | .beta_pi h1 h2 h3 h4 | .beta_fst h1 h2 h3 h4
    | .beta_snd h1 h2 h3 h4 | .beta_transport h1 h2 h3 h4 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ derivEpsLevels h3 ++ derivEpsLevels h4
    | .pi_eta h1 h2 h3 | .sigma_eta h1 h2 h3 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ derivEpsLevels h3
    | .cong_ElU c | .cong_trunc c => convEpsLevels c
    | .cong_path c1 c2 c3 => convEpsLevels c1 ++ convEpsLevels c2 ++ convEpsLevels c3
    | .cong_app h1 h2 c1 c2 =>
        derivEpsLevels h1 ++ derivEpsLevels h2 ++ convEpsLevels c1 ++ convEpsLevels c2
end

/-! ## 4. Renaming Admissibility (`deriv_ren` / `conv_ren`) -/

def RenOk (Γ₁ Γ₂ : ECtx) (σ : Nat → Nat) : Prop :=
  ∀ x A, lookup Γ₁ x = some A → lookup Γ₂ (σ x) = some (ren σ A)

theorem renOk_cons {Γ₁ Γ₂ : ECtx} {σ : Nat → Nat} (h : RenOk Γ₁ Γ₂ σ) (A : ETerm) :
    RenOk (A :: Γ₁) (ren σ A :: Γ₂) (liftRen σ) := by
  intro x B hlook
  cases x with
  | zero =>
    dsimp only [lookup] at hlook ⊢
    cases hlook
    dsimp only [liftRen]
    exact congrArg some (ren_shift σ A).symm
  | succ n =>
    dsimp only [lookup] at hlook ⊢
    cases hn : lookup Γ₁ n with
    | none => rw [hn] at hlook; cases hlook
    | some B' =>
      rw [hn] at hlook; cases hlook
      dsimp only [liftRen, lookup]
      rw [h n B' hn]
      exact congrArg some (ren_shift σ B').symm

theorem renOk_append_left (Γ Δ : ECtx) : RenOk Γ (Γ ++ Δ) id := by
  intro x A hlook
  rw [ren_id]
  exact lookup_append_left hlook

mutual
  def deriv_ren {S : Sig} {allowEps : Bool} {Γ₁ Γ₂ : ECtx} {σ : Nat → Nat}
      (hσ : RenOk Γ₁ Γ₂ σ) {t A : ETerm} (d : Deriv S allowEps Γ₁ t A) :
      Deriv S allowEps Γ₂ (ren σ t) (ren σ A) := by
    match d with
    | .var hlook => exact .var (hσ _ _ hlook)
    | .type => exact .type
    | .U => exact .U
    | .ElU hA => exact .ElU (deriv_ren hσ hA)
    | .omega => exact .omega
    | .El hp => exact .El (deriv_ren hσ hp)
    | .uBool => exact .uBool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .pi hA hB => exact .pi (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB)
    | .lam hA hB hb =>
      exact .lam (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren (renOk_cons hσ _) hb)
    | .app hA hB hf ha =>
      have hr := Deriv.app (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB)
        (deriv_ren hσ hf) (deriv_ren hσ ha)
      exact (ren_subst0 σ _ _).symm ▸ hr
    | .sigma hA hB => exact .sigma (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB)
    | .pair hA hB ha hb =>
      have hb' := deriv_ren hσ hb
      rw [ren_subst0] at hb'
      exact .pair (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren hσ ha) hb'
    | .fst hA hB hp => exact .fst (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren hσ hp)
    | .snd hA hB hp =>
      have hr := Deriv.snd (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren hσ hp)
      exact (ren_subst0 σ _ _).symm ▸ hr
    | .path hA ha hb => exact .path (deriv_ren hσ hA) (deriv_ren hσ ha) (deriv_ren hσ hb)
    | .refl hA ha => exact .refl (deriv_ren hσ hA) (deriv_ren hσ ha)
    | .transport hA hP ha hb hp hu =>
      have hu' := deriv_ren hσ hu
      rw [ren_subst0] at hu'
      have hr := Deriv.transport (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hP)
        (deriv_ren hσ ha) (deriv_ren hσ hb) (deriv_ren hσ hp) hu'
      exact (ren_subst0 σ _ _).symm ▸ hr
    | .trunc hA => exact .trunc (deriv_ren hσ hA)
    | .truncIn hA ha => exact .truncIn (deriv_ren hσ hA) (deriv_ren hσ ha)
    | .truncIsProp hA =>
      have hr := Deriv.truncIsProp (deriv_ren hσ hA)
      exact (ren_isPropTy σ _).symm ▸ hr
    | .truncElim hA hB hw hf ht =>
      have hw' := deriv_ren hσ hw
      rw [ren_isPropTy] at hw'
      have hf' := deriv_ren hσ hf
      dsimp only [ren] at hf'
      rw [ren_shift] at hf'
      exact .truncElim (deriv_ren hσ hA) (deriv_ren hσ hB) hw' hf' (deriv_ren hσ ht)
    | .eps h => exact (ren_epsTy σ _).symm ▸ .eps h
    | .epsExists => exact (congrArg ETerm.trunc (ren_epsTy σ _)).symm ▸ .epsExists
    | .indTy d hmem => exact .indTy d hmem
    | .indCtor d hmem hctor =>
      have hclosed := (deriv_scoped hctor trivial).1
      exact (ren_closed hclosed).symm ▸ .indCtor d hmem hctor
    | .conv ht hAB => exact .conv (deriv_ren hσ ht) (conv_ren hσ hAB)

  def conv_ren {S : Sig} {allowEps : Bool} {Γ₁ Γ₂ : ECtx} {σ : Nat → Nat}
      (hσ : RenOk Γ₁ Γ₂ σ) {t u A : ETerm} (c : ConvE S allowEps Γ₁ t u A) :
      ConvE S allowEps Γ₂ (ren σ t) (ren σ u) (ren σ A) := by
    match c with
    | .refl ht => exact .refl (deriv_ren hσ ht)
    | .symm h => exact .symm (conv_ren hσ h)
    | .trans h1 h2 => exact .trans (conv_ren hσ h1) (conv_ren hσ h2)
    | .conv_ty h1 hAB => exact .conv_ty (conv_ren hσ h1) (conv_ren hσ hAB)
    | .beta_pi hA hB hb ha =>
      have hr := ConvE.beta_pi (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB)
        (deriv_ren (renOk_cons hσ _) hb) (deriv_ren hσ ha)
      rw [← ren_subst0, ← ren_subst0] at hr
      exact hr
    | .pi_eta hA hB hf =>
      have hr := ConvE.pi_eta (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren hσ hf)
      dsimp only [ren]
      rw [ren_shift]
      exact hr
    | .beta_fst hA hB ha hb =>
      have hb' := deriv_ren hσ hb
      rw [ren_subst0] at hb'
      exact .beta_fst (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren hσ ha) hb'
    | .beta_snd hA hB ha hb =>
      have hb' := deriv_ren hσ hb
      rw [ren_subst0] at hb'
      have hr := ConvE.beta_snd (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB)
        (deriv_ren hσ ha) hb'
      exact (ren_subst0 σ _ _).symm ▸ hr
    | .sigma_eta hA hB hp =>
      exact .sigma_eta (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB) (deriv_ren hσ hp)
    | .beta_transport hA hP ha hu =>
      have hu' := deriv_ren hσ hu
      rw [ren_subst0] at hu'
      have hr := ConvE.beta_transport (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hP)
        (deriv_ren hσ ha) hu'
      exact (ren_subst0 σ _ _).symm ▸ hr
    | .cong_pi hA hB => exact .cong_pi (conv_ren hσ hA) (conv_ren (renOk_cons hσ _) hB)
    | .cong_sigma hA hB => exact .cong_sigma (conv_ren hσ hA) (conv_ren (renOk_cons hσ _) hB)
    | .cong_ElU hA => exact .cong_ElU (conv_ren hσ hA)
    | .cong_path hA ha hb => exact .cong_path (conv_ren hσ hA) (conv_ren hσ ha) (conv_ren hσ hb)
    | .cong_trunc hA => exact .cong_trunc (conv_ren hσ hA)
    | .cong_app hA hB hf ha =>
      have hr := ConvE.cong_app (deriv_ren hσ hA) (deriv_ren (renOk_cons hσ _) hB)
        (conv_ren hσ hf) (conv_ren hσ ha)
      exact (ren_subst0 σ _ _).symm ▸ hr
end

/-! ## 5. Step 1 of Theorem 4a: Level Abstraction (`absTerm`, `deriv_abs`) -/

def findIdx : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, ℓ =>
      if x = ℓ then some 0
      else (findIdx xs ℓ).map (· + 1)

def epsCtx (L : List Nat) : ECtx := L.map EpsTy

theorem findIdx_some_of_mem : ∀ {L : List Nat} {ℓ : Nat},
    ℓ ∈ L → ∃ i, findIdx L ℓ = some i ∧ lookup (epsCtx L) i = some (EpsTy ℓ)
  | [], _, h => by cases h
  | x :: xs, ℓ, h => by
      cases Nat.decEq x ℓ with
      | isTrue hxe =>
        subst hxe
        refine ⟨0, ?_, ?_⟩
        · dsimp only [findIdx]; rw [if_pos rfl]
        · dsimp only [epsCtx, List.map, lookup]; exact congrArg some (shift_epsTy x)
      | isFalse hxe =>
        have hmem : ℓ ∈ xs := by
          cases h with
          | head => exact False.elim (hxe rfl)
          | tail _ hm => exact hm
        rcases findIdx_some_of_mem hmem with ⟨i, hi, hlook⟩
        refine ⟨i + 1, ?_, ?_⟩
        · dsimp only [findIdx]; rw [if_neg hxe, hi]; rfl
        · change Option.map shift (lookup (epsCtx xs) i) = some (EpsTy ℓ)
          rw [hlook]; exact congrArg some (shift_epsTy ℓ)

/-- Abstract every `.eps ℓ` (for `ℓ ∈ L`) into a local context variable at index `d + i`
    (pointing into the appended suffix `epsCtx L` after a prefix context of length `d`). -/
def absTerm (L : List Nat) (d : Nat) : ETerm → ETerm
  | .var x => if x < d then .var x else .var (x + L.length)
  | .type u => .type u
  | .U ℓ => .U ℓ
  | .ElU A => .ElU (absTerm L d A)
  | .omega => .omega
  | .El p => .El (absTerm L d p)
  | .uBool => .uBool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .pi A B => .pi (absTerm L d A) (absTerm L (d + 1) B)
  | .lam A b => .lam (absTerm L d A) (absTerm L (d + 1) b)
  | .app f a => .app (absTerm L d f) (absTerm L d a)
  | .sigma A B => .sigma (absTerm L d A) (absTerm L (d + 1) B)
  | .pair a b => .pair (absTerm L d a) (absTerm L d b)
  | .fst p => .fst (absTerm L d p)
  | .snd p => .snd (absTerm L d p)
  | .path A a b => .path (absTerm L d A) (absTerm L d a) (absTerm L d b)
  | .refl A a => .refl (absTerm L d A) (absTerm L d a)
  | .transport A P a b p u =>
      .transport (absTerm L d A) (absTerm L (d + 1) P)
        (absTerm L d a) (absTerm L d b) (absTerm L d p) (absTerm L d u)
  | .trunc A => .trunc (absTerm L d A)
  | .truncIn a => .truncIn (absTerm L d a)
  | .truncIsProp A => .truncIsProp (absTerm L d A)
  | .truncElim A B w f t =>
      .truncElim (absTerm L d A) (absTerm L d B) (absTerm L d w) (absTerm L d f) (absTerm L d t)
  | .eps ℓ =>
      match findIdx L ℓ with
      | some i => .var (d + i)
      | none   => .eps ℓ
  | .epsExists ℓ => .epsExists ℓ
  | .indTy k => .indTy k
  | .indCtor k => .indCtor k

def absCtx (L : List Nat) : ECtx → ECtx
  | []     => []
  | A :: Γ => absTerm L Γ.length A :: absCtx L Γ

theorem absCtx_length (L : List Nat) : ∀ Γ : ECtx, (absCtx L Γ).length = Γ.length
  | []     => rfl
  | _ :: Γ => congrArg (· + 1) (absCtx_length L Γ)

theorem absTerm_epsTy (L : List Nat) (d ℓ : Nat) :
    absTerm L d (EpsTy ℓ) = EpsTy ℓ := by
  dsimp only [EpsTy, absTerm]
  rw [if_pos (Nat.zero_lt_succ d), if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ d))]

/-- Generalized shift commuting under `k` binders: `liftRen^k (· + 1)` sends `x < k` to `x`
    and `x ≥ k` to `x + 1`. -/
def liftN (k : Nat) (x : Nat) : Nat :=
  if x < k then x else x + 1

theorem liftRen_liftN (k : Nat) : ∀ x, liftRen (liftN k) x = liftN (k + 1) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [liftRen, liftN]
      cases Nat.decLt n k with
      | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
      | isFalse h =>
        have h' : ¬ n + 1 < k + 1 := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        rw [if_neg h, if_neg h']

theorem absTerm_liftShift (L : List Nat) : ∀ (t : ETerm) (d k : Nat),
    absTerm L (d + k + 1) (ren (liftN k) t) = ren (liftN k) (absTerm L (d + k) t)
  | .var x, d, k => by
      dsimp only [ren, absTerm, liftN]
      cases Nat.decLt x k with
      | isTrue hxk =>
        have hxd : x < d + k := Nat.lt_of_lt_of_le hxk (Nat.le_add_left k d)
        have hxd1 : x < d + k + 1 := Nat.lt_succ_of_lt hxd
        rw [if_pos hxk, if_pos hxd1, if_pos hxd]; dsimp only [ren, liftN]; rw [if_pos hxk]
      | isFalse hxk =>
        rw [if_neg hxk]
        cases Nat.decLt x (d + k) with
        | isTrue hxd =>
          rw [if_pos (Nat.succ_lt_succ hxd), if_pos hxd]; dsimp only [ren, liftN]; rw [if_neg hxk]
        | isFalse hxd =>
          have hxd1 : ¬ x + 1 < d + k + 1 := fun hc => hxd (Nat.lt_of_succ_lt_succ hc)
          have hxLk : ¬ x + L.length < k := fun hc => hxk (Nat.lt_of_le_of_lt (Nat.le_add_right x L.length) hc)
          rw [if_neg hxd1, if_neg hxd]; dsimp only [ren, liftN]; rw [if_neg hxLk]
          exact congrArg ETerm.var (Nat.succ_add x L.length)
  | .type _, _, _ | .U _, _, _ | .omega, _, _ | .uBool, _, _ | .btrue, _, _ | .bfalse, _, _
  | .epsExists _, _, _ | .indTy _, _, _ | .indCtor _, _, _ => rfl
  | .eps ℓ, d, k => by
      dsimp only [ren, absTerm]
      cases findIdx L ℓ with
      | none => rfl
      | some i =>
        dsimp only [ren, liftN]
        have hnk : ¬ d + k + i < k :=
          Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left k d) (Nat.le_add_right _ i))
        rw [if_neg hnk]
        exact congrArg ETerm.var (Nat.succ_add (d + k) i)
  | .ElU A, d, k => congrArg ETerm.ElU (absTerm_liftShift L A d k)
  | .El p, d, k => congrArg ETerm.El (absTerm_liftShift L p d k)
  | .fst p, d, k => congrArg ETerm.fst (absTerm_liftShift L p d k)
  | .snd p, d, k => congrArg ETerm.snd (absTerm_liftShift L p d k)
  | .trunc A, d, k => congrArg ETerm.trunc (absTerm_liftShift L A d k)
  | .truncIn a, d, k => congrArg ETerm.truncIn (absTerm_liftShift L a d k)
  | .truncIsProp A, d, k => congrArg ETerm.truncIsProp (absTerm_liftShift L A d k)
  | .app f a, d, k => congrArg₂ ETerm.app (absTerm_liftShift L f d k) (absTerm_liftShift L a d k)
  | .pair a b, d, k => congrArg₂ ETerm.pair (absTerm_liftShift L a d k) (absTerm_liftShift L b d k)
  | .refl A a, d, k => congrArg₂ ETerm.refl (absTerm_liftShift L A d k) (absTerm_liftShift L a d k)
  | .path A a b, d, k =>
      congrArg₃ ETerm.path (absTerm_liftShift L A d k) (absTerm_liftShift L a d k) (absTerm_liftShift L b d k)
  | .truncElim A B w f t, d, k => by
      dsimp only [ren, absTerm]
      rw [absTerm_liftShift L A d k, absTerm_liftShift L B d k, absTerm_liftShift L w d k,
          absTerm_liftShift L f d k, absTerm_liftShift L t d k]
  | .pi A B, d, k => by
      dsimp only [ren, absTerm]
      rw [absTerm_liftShift L A d k, ren_ext (liftRen_liftN k) B, ren_ext (liftRen_liftN k)]
      exact congrArg (ETerm.pi _) (absTerm_liftShift L B d (k + 1))
  | .lam A b, d, k => by
      dsimp only [ren, absTerm]
      rw [absTerm_liftShift L A d k, ren_ext (liftRen_liftN k) b, ren_ext (liftRen_liftN k)]
      exact congrArg (ETerm.lam _) (absTerm_liftShift L b d (k + 1))
  | .sigma A B, d, k => by
      dsimp only [ren, absTerm]
      rw [absTerm_liftShift L A d k, ren_ext (liftRen_liftN k) B, ren_ext (liftRen_liftN k)]
      exact congrArg (ETerm.sigma _) (absTerm_liftShift L B d (k + 1))
  | .transport A P a b p u, d, k => by
      dsimp only [ren, absTerm]
      rw [absTerm_liftShift L A d k, ren_ext (liftRen_liftN k) P, ren_ext (liftRen_liftN k),
          absTerm_liftShift L a d k, absTerm_liftShift L b d k,
          absTerm_liftShift L p d k, absTerm_liftShift L u d k]
      exact congrArg (fun X => ETerm.transport _ X _ _ _ _) (absTerm_liftShift L P d (k + 1))

theorem absTerm_shift (L : List Nat) (d : Nat) (t : ETerm) :
    absTerm L (d + 1) (shift t) = shift (absTerm L d t) := by
  dsimp only [shift]
  have h0 : ∀ x, x + 1 = liftN 0 x := fun _ => rfl
  rw [ren_ext h0 t, ren_ext h0]
  exact absTerm_liftShift L t d 0

theorem absTerm_isPropTy (L : List Nat) (d : Nat) (B : ETerm) :
    absTerm L d (isPropTy B) = isPropTy (absTerm L d B) := by
  dsimp only [isPropTy, absTerm]
  rw [absTerm_shift L d B, absTerm_shift L (d + 1) (shift B), absTerm_shift L d B,
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ d)),
      if_pos (Nat.zero_lt_succ (d + 1))]

/-- Generalized substitution of `a` at de Bruijn index `k` commutes with `absTerm`. -/
def subAt (k : Nat) (a : ETerm) : Nat → ETerm
  | x =>
      if x < k then .var x
      else if x = k then a
      else .var (x - 1)

theorem liftSub_subAt (k : Nat) (a : ETerm) :
    ∀ x, liftSub (subAt k a) x = subAt (k + 1) (shift a) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [liftSub, subAt]
      cases Nat.decLt n k with
      | isTrue hlt => rw [if_pos hlt, if_pos (Nat.succ_lt_succ hlt)]; rfl
      | isFalse hlt =>
        have hlt' : ¬ n + 1 < k + 1 := fun hc => hlt (Nat.lt_of_succ_lt_succ hc)
        rw [if_neg hlt, if_neg hlt']
        cases Nat.decEq n k with
        | isTrue heq => rw [if_pos heq, if_pos (congrArg (· + 1) heq)]
        | isFalse heq =>
          have heq' : ¬ n + 1 = k + 1 := fun hc => heq (Nat.succ.inj hc)
          rw [if_neg heq, if_neg heq']
          have hpos : 0 < n := by
            cases n with
            | zero =>
              cases k with
              | zero => exact False.elim (heq rfl)
              | succ _ => exact False.elim (hlt (Nat.zero_lt_succ _))
            | succ _ => exact Nat.zero_lt_succ _
          dsimp only [shift, ren]
          exact congrArg ETerm.var (by
            cases n with
            | zero => exact False.elim (Nat.lt_irrefl 0 hpos)
            | succ m => rfl)

theorem absTerm_subAt (L : List Nat) :
    ∀ (d k : Nat) (a t : ETerm),
      absTerm L (d + k) (subst (subAt k a) t) =
      subst (subAt k (absTerm L (d + k) a)) (absTerm L (d + k + 1) t)
  | d, k, a, .var x => by
      dsimp only [subst, subAt]
      cases Nat.decLt x k with
      | isTrue hlt =>
        have hxd : x < d + k := Nat.lt_of_lt_of_le hlt (Nat.le_add_left k d)
        rw [if_pos hlt]
        dsimp only [absTerm]
        rw [if_pos hxd, if_pos (Nat.lt_succ_of_lt hxd)]
        dsimp only [subst, subAt]
        rw [if_pos hlt]
      | isFalse hlt =>
        rw [if_neg hlt]
        cases Nat.decEq x k with
        | isTrue heq =>
          subst heq
          have hkd1 : x < d + x + 1 := Nat.lt_succ_of_le (Nat.le_add_left x d)
          rw [if_pos rfl]
          dsimp only [absTerm]
          rw [if_pos hkd1]
          dsimp only [subst, subAt]
          rw [if_neg hlt, if_pos rfl]
        | isFalse heq =>
          rw [if_neg heq]
          have hgt : k < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          cases x with
          | zero => exact False.elim (Nat.not_lt_zero k hgt)
          | succ m =>
            have hmk : k ≤ m := Nat.le_of_lt_succ hgt
            rw [Nat.add_sub_cancel]
            dsimp only [absTerm]
            cases Nat.decLt m (d + k) with
            | isTrue hmd =>
              rw [if_pos hmd, if_pos (Nat.succ_lt_succ hmd)]
              dsimp only [subst, subAt]
              rw [if_neg hlt, if_neg heq]; rfl
            | isFalse hmd =>
              have hmd1 : ¬ m + 1 < d + k + 1 := fun hc => hmd (Nat.lt_of_succ_lt_succ hc)
              have hmLk : ¬ m + 1 + L.length < k := fun hc =>
                Nat.not_lt_of_le (Nat.le_trans hmk (Nat.le_trans (Nat.le_succ m) (Nat.le_add_right _ _))) hc
              have hmLeq : ¬ m + 1 + L.length = k := fun hc => by
                have hle : k ≤ m + L.length := Nat.le_trans hmk (Nat.le_add_right m L.length)
                have hlt' : m + L.length < m + 1 + L.length := by rw [Nat.succ_add]; exact Nat.lt_succ_self _
                rw [hc] at hlt'
                exact Nat.not_lt_of_le hle hlt'
              rw [if_neg hmd, if_neg hmd1]
              dsimp only [subst, subAt]
              rw [if_neg hmLk, if_neg hmLeq]
              exact congrArg ETerm.var (by rw [Nat.succ_add]; rfl)
  | _, _, _, .type _ | _, _, _, .U _ | _, _, _, .omega | _, _, _, .uBool
  | _, _, _, .btrue | _, _, _, .bfalse | _, _, _, .epsExists _
  | _, _, _, .indTy _ | _, _, _, .indCtor _ => rfl
  | d, k, a, .eps ℓ => by
      dsimp only [subst, absTerm]
      cases findIdx L ℓ with
      | none => rfl
      | some i =>
        dsimp only [subst, subAt]
        have hlt : ¬ d + k + 1 + i < k := fun hc =>
          Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left k d)
            (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ i))) hc
        have heq : ¬ d + k + 1 + i = k := fun hc => by
          have hle : k ≤ d + k + i := Nat.le_trans (Nat.le_add_left k d) (Nat.le_add_right _ i)
          have hlt' : d + k + i < d + k + 1 + i := by rw [Nat.succ_add]; exact Nat.lt_succ_self _
          rw [hc] at hlt'
          exact Nat.not_lt_of_le hle hlt'
        rw [if_neg hlt, if_neg heq]
        exact congrArg ETerm.var (by rw [Nat.succ_add]; rfl)
  | d, k, a, .ElU A => congrArg ETerm.ElU (absTerm_subAt L d k a A)
  | d, k, a, .El p => congrArg ETerm.El (absTerm_subAt L d k a p)
  | d, k, a, .fst p => congrArg ETerm.fst (absTerm_subAt L d k a p)
  | d, k, a, .snd p => congrArg ETerm.snd (absTerm_subAt L d k a p)
  | d, k, a, .trunc A => congrArg ETerm.trunc (absTerm_subAt L d k a A)
  | d, k, a, .truncIn t => congrArg ETerm.truncIn (absTerm_subAt L d k a t)
  | d, k, a, .truncIsProp A => congrArg ETerm.truncIsProp (absTerm_subAt L d k a A)
  | d, k, a, .app f x => congrArg₂ ETerm.app (absTerm_subAt L d k a f) (absTerm_subAt L d k a x)
  | d, k, a, .pair x y => congrArg₂ ETerm.pair (absTerm_subAt L d k a x) (absTerm_subAt L d k a y)
  | d, k, a, .refl A x => congrArg₂ ETerm.refl (absTerm_subAt L d k a A) (absTerm_subAt L d k a x)
  | d, k, a, .path A x y =>
      congrArg₃ ETerm.path (absTerm_subAt L d k a A) (absTerm_subAt L d k a x) (absTerm_subAt L d k a y)
  | d, k, a, .truncElim A B w f t => by
      dsimp only [subst, absTerm]
      rw [absTerm_subAt L d k a A, absTerm_subAt L d k a B, absTerm_subAt L d k a w,
          absTerm_subAt L d k a f, absTerm_subAt L d k a t]
  | d, k, a, .pi A B => by
      dsimp only [subst, absTerm]
      rw [absTerm_subAt L d k a A, subst_ext (liftSub_subAt k a) B,
          subst_ext (liftSub_subAt k (absTerm L (d + k) a)),
          ← absTerm_shift L (d + k) a]
      exact congrArg (ETerm.pi _) (absTerm_subAt L d (k + 1) (shift a) B)
  | d, k, a, .lam A b => by
      dsimp only [subst, absTerm]
      rw [absTerm_subAt L d k a A, subst_ext (liftSub_subAt k a) b,
          subst_ext (liftSub_subAt k (absTerm L (d + k) a)),
          ← absTerm_shift L (d + k) a]
      exact congrArg (ETerm.lam _) (absTerm_subAt L d (k + 1) (shift a) b)
  | d, k, a, .sigma A B => by
      dsimp only [subst, absTerm]
      rw [absTerm_subAt L d k a A, subst_ext (liftSub_subAt k a) B,
          subst_ext (liftSub_subAt k (absTerm L (d + k) a)),
          ← absTerm_shift L (d + k) a]
      exact congrArg (ETerm.sigma _) (absTerm_subAt L d (k + 1) (shift a) B)
  | d, k, a, .transport A P x y p u => by
      dsimp only [subst, absTerm]
      rw [absTerm_subAt L d k a A, subst_ext (liftSub_subAt k a) P,
          subst_ext (liftSub_subAt k (absTerm L (d + k) a)),
          ← absTerm_shift L (d + k) a,
          absTerm_subAt L d k a x, absTerm_subAt L d k a y,
          absTerm_subAt L d k a p, absTerm_subAt L d k a u]
      exact congrArg (fun X => ETerm.transport _ X _ _ _ _) (absTerm_subAt L d (k + 1) (shift a) P)

theorem absTerm_subst0 (L : List Nat) (d : Nat) (a t : ETerm) :
    absTerm L d (subst0 a t) = subst0 (absTerm L d a) (absTerm L (d + 1) t) := by
  have h1 : ∀ x, sub0 a x = subAt 0 a x := fun | 0 => rfl | _ + 1 => rfl
  have h2 : ∀ x, sub0 (absTerm L d a) x = subAt 0 (absTerm L d a) x := fun | 0 => rfl | _ + 1 => rfl
  dsimp only [subst0]
  rw [subst_ext h1 t, subst_ext h2]
  exact absTerm_subAt L d 0 a t

theorem absTerm_eq_self (L : List Nat) :
    ∀ {d : Nat} {t : ETerm}, epsFree t → allVarsBelow d t → absTerm L d t = t
  | d, .var x, _, hx => by
      dsimp only [allVarsBelow] at hx
      dsimp only [absTerm]; rw [if_pos hx]
  | _, .type _, _, _ | _, .U _, _, _ | _, .omega, _, _ | _, .uBool, _, _
  | _, .btrue, _, _ | _, .bfalse, _, _ | _, .epsExists _, _, _
  | _, .indTy _, _, _ | _, .indCtor _, _, _ => rfl
  | _, .eps _, hf, _ => False.elim hf
  | _, .ElU _, hf, hs => congrArg ETerm.ElU (absTerm_eq_self L hf hs)
  | _, .El _, hf, hs => congrArg ETerm.El (absTerm_eq_self L hf hs)
  | _, .fst _, hf, hs => congrArg ETerm.fst (absTerm_eq_self L hf hs)
  | _, .snd _, hf, hs => congrArg ETerm.snd (absTerm_eq_self L hf hs)
  | _, .trunc _, hf, hs => congrArg ETerm.trunc (absTerm_eq_self L hf hs)
  | _, .truncIn _, hf, hs => congrArg ETerm.truncIn (absTerm_eq_self L hf hs)
  | _, .truncIsProp _, hf, hs => congrArg ETerm.truncIsProp (absTerm_eq_self L hf hs)
  | _, .pi _ _, ⟨hf1, hf2⟩, ⟨hs1, hs2⟩ =>
      congrArg₂ ETerm.pi (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2)
  | _, .lam _ _, ⟨hf1, hf2⟩, ⟨hs1, hs2⟩ =>
      congrArg₂ ETerm.lam (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2)
  | _, .sigma _ _, ⟨hf1, hf2⟩, ⟨hs1, hs2⟩ =>
      congrArg₂ ETerm.sigma (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2)
  | _, .app _ _, ⟨hf1, hf2⟩, ⟨hs1, hs2⟩ =>
      congrArg₂ ETerm.app (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2)
  | _, .pair _ _, ⟨hf1, hf2⟩, ⟨hs1, hs2⟩ =>
      congrArg₂ ETerm.pair (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2)
  | _, .refl _ _, ⟨hf1, hf2⟩, ⟨hs1, hs2⟩ =>
      congrArg₂ ETerm.refl (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2)
  | _, .path _ _ _, ⟨hf1, hf2, hf3⟩, ⟨hs1, hs2, hs3⟩ =>
      congrArg₃ ETerm.path (absTerm_eq_self L hf1 hs1) (absTerm_eq_self L hf2 hs2) (absTerm_eq_self L hf3 hs3)
  | _, .transport _ _ _ _ _ _, ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩, ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ => by
      dsimp only [absTerm]
      rw [absTerm_eq_self L hf1 hs1, absTerm_eq_self L hf2 hs2, absTerm_eq_self L hf3 hs3,
          absTerm_eq_self L hf4 hs4, absTerm_eq_self L hf5 hs5, absTerm_eq_self L hf6 hs6]
  | _, .truncElim _ _ _ _ _, ⟨hf1, hf2, hf3, hf4, hf5⟩, ⟨hs1, hs2, hs3, hs4, hs5⟩ => by
      dsimp only [absTerm]
      rw [absTerm_eq_self L hf1 hs1, absTerm_eq_self L hf2 hs2, absTerm_eq_self L hf3 hs3,
          absTerm_eq_self L hf4 hs4, absTerm_eq_self L hf5 hs5]

theorem absCtx_eq_self (L : List Nat) :
    ∀ {Γ : ECtx}, WfScopeCtx Γ → ctxEpsFree Γ → absCtx L Γ = Γ
  | [], _, _ => rfl
  | _ :: _, ⟨hs, hΓs⟩, ⟨hf, hΓf⟩ =>
      congrArg₂ List.cons (absTerm_eq_self L hf hs) (absCtx_eq_self L hΓs hΓf)

theorem lookup_absCtx_append (L : List Nat) :
    ∀ {Γ : ECtx} {x : Nat} {A : ETerm},
      lookup Γ x = some A →
      lookup (absCtx L Γ ++ epsCtx L) x = some (absTerm L Γ.length A)
  | [], _, _, h => by cases h
  | B :: Γ, 0, A, h => by
      dsimp only [lookup] at h; cases h
      dsimp only [absCtx, List.cons_append, lookup]
      exact congrArg some (absTerm_shift L Γ.length B).symm
  | _ :: Γ, n + 1, A, h => by
      dsimp only [lookup] at h
      cases hlook : lookup Γ n with
      | none => rw [hlook] at h; cases h
      | some A' =>
        rw [hlook] at h; cases h
        dsimp only [absCtx, List.cons_append, lookup]
        rw [lookup_absCtx_append L hlook]
        exact congrArg some (absTerm_shift L Γ.length A').symm

theorem lookup_append_epsCtx (L : List Nat) :
    ∀ (Γ : ECtx) {i ℓ : Nat},
      lookup (epsCtx L) i = some (EpsTy ℓ) →
      lookup (Γ ++ epsCtx L) (Γ.length + i) = some (EpsTy ℓ)
  | [], _, _, h => by dsimp only [List.nil_append, List.length_nil]; rw [Nat.zero_add]; exact h
  | _ :: Γ, i, ℓ, h => by
      dsimp only [List.cons_append, List.length_cons]
      rw [Nat.succ_add]
      dsimp only [lookup]
      rw [lookup_append_epsCtx L Γ h]
      exact congrArg some (shift_epsTy ℓ)

private theorem mem_append_left_sub {α : Type} {a b c : List α}
    (h : ∀ x ∈ a ++ b, x ∈ c) : ∀ x ∈ a, x ∈ c :=
  fun x hx => h x (List.mem_append_left b hx)

private theorem mem_append_right_sub {α : Type} {a b c : List α}
    (h : ∀ x ∈ a ++ b, x ∈ c) : ∀ x ∈ b, x ∈ c :=
  fun x hx => h x (List.mem_append_right a hx)

/- Level Abstraction: Replaces every `.eps ℓ` (with `ℓ ∈ L`) in a `Deriv S allowEps`
   derivation by the corresponding local variable in `epsCtx L`, yielding a `Deriv S false`
   derivation! Uses `hSig : WfSig S false` at `.indCtor`. -/
mutual
  def deriv_abs {S : Sig} (hSig : WfSig S false) (L : List Nat) {allowEps : Bool}
      {Γ : ECtx} {t A : ETerm} (d : Deriv S allowEps Γ t A)
      (hL : ∀ ℓ ∈ derivEpsLevels d, ℓ ∈ L) :
      Deriv S false (absCtx L Γ ++ epsCtx L) (absTerm L Γ.length t) (absTerm L Γ.length A) := by
    match d with
    | .var hlook =>
      have hlt := lookup_lt_length hlook
      dsimp only [absTerm]; rw [if_pos hlt]
      exact .var (lookup_absCtx_append L hlook)
    | .type => exact .type
    | .U => exact .U
    | .ElU hA => exact .ElU (deriv_abs hSig L hA hL)
    | .omega => exact .omega
    | .El hp => exact .El (deriv_abs hSig L hp hL)
    | .uBool => exact .uBool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .pi hA hB =>
      exact .pi (deriv_abs hSig L hA (mem_append_left_sub hL))
                (deriv_abs hSig L hB (mem_append_right_sub hL))
    | .lam hA hB hb =>
      exact .lam
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hb (mem_append_right_sub hL))
    | .app hA hB hf ha =>
      have hr := Deriv.app
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hf (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L ha (mem_append_right_sub hL))
      exact (absTerm_subst0 L Γ.length _ _).symm ▸ hr
    | .sigma hA hB =>
      exact .sigma (deriv_abs hSig L hA (mem_append_left_sub hL))
                   (deriv_abs hSig L hB (mem_append_right_sub hL))
    | .pair hA hB ha hb =>
      have hb' := deriv_abs hSig L hb (mem_append_right_sub hL)
      rw [absTerm_subst0] at hb'
      exact .pair
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub hL)))
        hb'
    | .fst hA hB hp =>
      exact .fst
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hp (mem_append_right_sub hL))
    | .snd hA hB hp =>
      have hr := Deriv.snd
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hp (mem_append_right_sub hL))
      exact (absTerm_subst0 L Γ.length _ _).symm ▸ hr
    | .path hA ha hb =>
      exact .path
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hb (mem_append_right_sub hL))
    | .refl hA ha =>
      exact .refl (deriv_abs hSig L hA (mem_append_left_sub hL))
                  (deriv_abs hSig L ha (mem_append_right_sub hL))
    | .transport hA hP ha hb hp hu =>
      have hu' := deriv_abs hSig L hu (mem_append_right_sub hL)
      rw [absTerm_subst0] at hu'
      have hr := Deriv.transport
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))))
        (deriv_abs hSig L hP (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))))
        (deriv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL)))))
        (deriv_abs hSig L hb (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hp (mem_append_right_sub (mem_append_left_sub hL)))
        hu'
      exact (absTerm_subst0 L Γ.length _ _).symm ▸ hr
    | .trunc hA => exact .trunc (deriv_abs hSig L hA hL)
    | .truncIn hA ha =>
      exact .truncIn (deriv_abs hSig L hA (mem_append_left_sub hL))
                     (deriv_abs hSig L ha (mem_append_right_sub hL))
    | .truncIsProp hA =>
      have hr := Deriv.truncIsProp (deriv_abs hSig L hA hL)
      exact (absTerm_isPropTy L Γ.length _).symm ▸ hr
    | .truncElim hA hB hw hf ht =>
      have hw' := deriv_abs hSig L hw (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL)))
      rw [absTerm_isPropTy] at hw'
      have hf' := deriv_abs hSig L hf (mem_append_right_sub (mem_append_left_sub hL))
      dsimp only [absTerm] at hf'
      rw [absTerm_shift] at hf'
      exact .truncElim
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL)))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL)))))
        hw' hf' (deriv_abs hSig L ht (mem_append_right_sub hL))
    | .eps (ℓ := ℓ) _ =>
      have hmem : ℓ ∈ L := hL ℓ (List.Mem.head _)
      have hex := findIdx_some_of_mem hmem
      -- Match constructively on `findIdx L ℓ`
      dsimp only [absTerm]
      cases hfi : findIdx L ℓ with
      | none =>
        exact False.elim (by
          rcases hex with ⟨_, hi, _⟩
          rw [hfi] at hi; cases hi)
      | some i =>
        have hlook : lookup (epsCtx L) i = some (EpsTy ℓ) := by
          rcases hex with ⟨j, hj, hlj⟩
          rw [hfi] at hj; cases hj; exact hlj
        rw [absTerm_epsTy]
        have hlook' := lookup_append_epsCtx L (absCtx L Γ) hlook
        rw [absCtx_length] at hlook'
        exact .var hlook'
    | .epsExists (ℓ := ℓ) =>
      dsimp only [absTerm]; rw [absTerm_epsTy]; exact .epsExists
    | .indTy d hmem => exact .indTy d hmem
    | .indCtor d hmem _ =>
      have hctor := hSig d hmem
      have hfree := (deriv_false_epsFree hctor trivial).1
      have hclosed := (deriv_scoped hctor trivial).1
      have hsc : allVarsBelow Γ.length d.ctorType :=
        (ren_closed hclosed) ▸ allVarsBelow_ren (σ := id) (fun _ hx => False.elim (Nat.not_lt_zero _ hx)) hclosed
      rw [absTerm_eq_self L hfree hsc]
      exact .indCtor d hmem hctor
    | .conv ht hAB =>
      exact .conv (deriv_abs hSig L ht (mem_append_left_sub hL))
                  (conv_abs hSig L hAB (mem_append_right_sub hL))

  def conv_abs {S : Sig} (hSig : WfSig S false) (L : List Nat) {allowEps : Bool}
      {Γ : ECtx} {t u A : ETerm} (c : ConvE S allowEps Γ t u A)
      (hL : ∀ ℓ ∈ convEpsLevels c, ℓ ∈ L) :
      ConvE S false (absCtx L Γ ++ epsCtx L)
        (absTerm L Γ.length t) (absTerm L Γ.length u) (absTerm L Γ.length A) := by
    match c with
    | .refl ht => exact .refl (deriv_abs hSig L ht hL)
    | .symm h => exact .symm (conv_abs hSig L h hL)
    | .trans h1 h2 =>
      exact .trans (conv_abs hSig L h1 (mem_append_left_sub hL))
                   (conv_abs hSig L h2 (mem_append_right_sub hL))
    | .conv_ty h1 hAB =>
      exact .conv_ty (conv_abs hSig L h1 (mem_append_left_sub hL))
                     (conv_abs hSig L hAB (mem_append_right_sub hL))
    | .beta_pi hA hB hb ha =>
      have hr := ConvE.beta_pi
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hb (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L ha (mem_append_right_sub hL))
      dsimp only [List.length_cons] at hr
      rw [← absTerm_subst0, ← absTerm_subst0] at hr
      exact hr
    | .pi_eta hA hB hf =>
      have hr := ConvE.pi_eta
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hf (mem_append_right_sub hL))
      dsimp only [absTerm]
      rw [absTerm_shift, if_pos (Nat.zero_lt_succ Γ.length)]
      exact hr
    | .beta_fst hA hB ha hb =>
      have hb' := deriv_abs hSig L hb (mem_append_right_sub hL)
      rw [absTerm_subst0] at hb'
      exact .beta_fst
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub hL)))
        hb'
    | .beta_snd hA hB ha hb =>
      have hb' := deriv_abs hSig L hb (mem_append_right_sub hL)
      rw [absTerm_subst0] at hb'
      have hr := ConvE.beta_snd
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub hL)))
        hb'
      exact (absTerm_subst0 L Γ.length _ _).symm ▸ hr
    | .sigma_eta hA hB hp =>
      exact .sigma_eta
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub hL)))
        (deriv_abs hSig L hp (mem_append_right_sub hL))
    | .beta_transport hA hP ha hu =>
      have hu' := deriv_abs hSig L hu (mem_append_right_sub hL)
      rw [absTerm_subst0] at hu'
      have hr := ConvE.beta_transport
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hP (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub hL)))
        hu'
      exact (absTerm_subst0 L Γ.length _ _).symm ▸ hr
    | .cong_pi hA hB =>
      exact .cong_pi (conv_abs hSig L hA (mem_append_left_sub hL))
                     (conv_abs hSig L hB (mem_append_right_sub hL))
    | .cong_sigma hA hB =>
      exact .cong_sigma (conv_abs hSig L hA (mem_append_left_sub hL))
                        (conv_abs hSig L hB (mem_append_right_sub hL))
    | .cong_ElU hA => exact .cong_ElU (conv_abs hSig L hA hL)
    | .cong_path hA ha hb =>
      exact .cong_path
        (conv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub hL)))
        (conv_abs hSig L ha (mem_append_right_sub (mem_append_left_sub hL)))
        (conv_abs hSig L hb (mem_append_right_sub hL))
    | .cong_trunc hA => exact .cong_trunc (conv_abs hSig L hA hL)
    | .cong_app hA hB hf ha =>
      have hr := ConvE.cong_app
        (deriv_abs hSig L hA (mem_append_left_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (deriv_abs hSig L hB (mem_append_right_sub (mem_append_left_sub (mem_append_left_sub hL))))
        (conv_abs hSig L hf (mem_append_right_sub (mem_append_left_sub hL)))
        (conv_abs hSig L ha (mem_append_right_sub hL))
      exact (absTerm_subst0 L Γ.length _ _).symm ▸ hr
end

/-! ## 6. Step 2 of Theorem 4a: Iterative Truncation Elimination (`elimEpsCtx`, `eps_elim`) -/

/-- Moves variable `k` (the first entry of `epsCtx (ℓ :: L')`) to index `0`, shifting
    `0 .. k-1` up by 1 and leaving `> k` unchanged. -/
def swapToHead (k : Nat) (x : Nat) : Nat :=
  if x < k then x + 1
  else if x = k then 0
  else x

theorem lookup_epsCtx_is_epsTy : ∀ {L : List Nat} {j : Nat} {A : ETerm},
    lookup (epsCtx L) j = some A → ∃ ℓ, A = EpsTy ℓ
  | [], _, _, h => by cases h
  | ℓ :: _, 0, A, h => by
      dsimp only [epsCtx, List.map, lookup] at h
      cases h; exact ⟨ℓ, shift_epsTy ℓ⟩
  | _ :: L, n + 1, A, h => by
      change Option.map shift (lookup (epsCtx L) n) = some A at h
      cases hlook : lookup (epsCtx L) n with
      | none => rw [hlook] at h; cases h
      | some A' =>
        rw [hlook] at h; cases h
        rcases lookup_epsCtx_is_epsTy hlook with ⟨ℓ, rfl⟩
        exact ⟨ℓ, shift_epsTy ℓ⟩

theorem lookup_append_split : ∀ (Γ Δ : ECtx) (x : Nat) (A : ETerm),
    lookup (Γ ++ Δ) x = some A →
    (x < Γ.length ∧ lookup Γ x = some A) ∨
    (∃ j, x = Γ.length + j ∧ ∃ B, lookup Δ j = some B ∧ A = ren (· + Γ.length) B)
  | [], Δ, x, A, h =>
      Or.inr ⟨x, (Nat.zero_add x).symm, A, h, (ren_ext (fun _ => rfl) A ▸ (ren_id A).symm)⟩
  | B :: Γ, Δ, 0, A, h =>
      Or.inl ⟨Nat.zero_lt_succ _, h⟩
  | _ :: Γ, Δ, n + 1, A, h => by
      dsimp only [List.cons_append, lookup] at h
      cases hlook : lookup (Γ ++ Δ) n with
      | none => rw [hlook] at h; cases h
      | some A' =>
        rw [hlook] at h; cases h
        rcases lookup_append_split Γ Δ n A' hlook with ⟨hlt, hΓ⟩ | ⟨j, hnj, B', hΔ, hA'⟩
        · exact Or.inl ⟨Nat.succ_lt_succ hlt, by dsimp only [lookup]; rw [hΓ]; rfl⟩
        · refine Or.inr ⟨j, by dsimp only [List.length_cons]; rw [hnj, Nat.succ_add], B', hΔ, ?_⟩
          dsimp only [shift]
          rw [hA', ren_comp]
          apply ren_ext; intro y; exact (Nat.add_assoc y Γ.length 1).symm

theorem renOk_swapToHead {Γ : ECtx} (hΓ : WfScopeCtx Γ) (ℓ : Nat) (L' : List Nat) :
    RenOk (Γ ++ EpsTy ℓ :: epsCtx L') (EpsTy ℓ :: (Γ ++ epsCtx L')) (swapToHead Γ.length) := by
  intro x A hlook
  rcases lookup_append_split Γ (EpsTy ℓ :: epsCtx L') x A hlook with
    ⟨hlt, hΓlook⟩ | ⟨j, hxj, B, hΔlook, hAeq⟩
  · -- `x < Γ.length`: `swapToHead Γ.length x = x + 1`, and `allVarsBelow Γ.length A`
    have hAscope := allVarsBelow_lookup hΓ hΓlook
    have hrenA : ren (swapToHead Γ.length) A = shift A :=
      ren_eq_of_allVarsBelow (fun y hy => by dsimp only [swapToHead]; rw [if_pos hy]) hAscope
    dsimp only [swapToHead]; rw [if_pos hlt]
    dsimp only [lookup]
    rw [lookup_append_left hΓlook, hrenA]
    rfl
  · -- `x = Γ.length + j`
    cases j with
    | zero =>
      dsimp only [lookup] at hΔlook; cases hΔlook
      have hA : A = EpsTy ℓ := by
        rw [hAeq, shift_epsTy, ren_epsTy]
      rw [hxj, Nat.add_zero, hA]
      dsimp only [swapToHead]
      rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
      dsimp only [lookup]
      rw [shift_epsTy, ren_epsTy]
    | succ m =>
      dsimp only [lookup] at hΔlook
      cases hm : lookup (epsCtx L') m with
      | none => rw [hm] at hΔlook; cases hΔlook
      | some B' =>
        rw [hm] at hΔlook; cases hΔlook
        rcases lookup_epsCtx_is_epsTy hm with ⟨ℓ', rfl⟩
        have hA : A = EpsTy ℓ' := by
          rw [hAeq, shift_epsTy, ren_epsTy]
        have hnotlt : ¬ Γ.length + (m + 1) < Γ.length :=
          Nat.not_lt_of_le (Nat.le_add_right _ _)
        have hnoteq : ¬ Γ.length + (m + 1) = Γ.length := fun hc =>
          Nat.not_lt_zero m (by
            have h1 : Γ.length + (m + 1) = Γ.length + 0 := hc
            have h2 := Nat.add_left_cancel h1
            cases h2)
        rw [hxj, hA]
        dsimp only [swapToHead]
        rw [if_neg hnotlt, if_neg hnoteq]
        have hstep : Γ.length + (m + 1) = (Γ.length + m) + 1 := (Nat.add_assoc _ _ _).symm
        rw [hstep]
        dsimp only [lookup]
        rw [lookup_append_epsCtx L' Γ hm]
        dsimp only [Option.map]
        rw [shift_epsTy, ren_epsTy]

/-- Iteratively eliminates the appended `epsCtx L` assumptions using `.lam`, `.epsExists`,
    and `.truncElim` into the hProp `φ`. Constructively returns both the new proof term
    and its `Deriv S false Γ t' φ` derivation! -/
def elimEpsCtx {S : Sig} {Γ : ECtx} {φ w : ETerm} {v : Nat}
    (hΓ : WfScopeCtx Γ)
    (hφScope : allVarsBelow Γ.length φ)
    (hφTy : Deriv S false Γ φ (.type v))
    (hProp : Deriv S false Γ w (isPropTy φ)) :
    ∀ (L : List Nat) (t : ETerm),
      Deriv S false (Γ ++ epsCtx L) t φ →
      Σ t' : ETerm, Deriv S false Γ t' φ
  | [], t, d =>
      ⟨t, (List.append_nil Γ) ▸ d⟩
  | ℓ :: L', t, d => by
      -- 1. Move `EpsTy ℓ` from index `Γ.length` to head (index `0`)
      have dSwap := deriv_ren (renOk_swapToHead hΓ ℓ L') d
      have hrenφ : ren (swapToHead Γ.length) φ = shift φ :=
        ren_eq_of_allVarsBelow (fun y hy => by dsimp only [swapToHead]; rw [if_pos hy]) hφScope
      rw [hrenφ] at dSwap
      -- 2. Weaken `φ : type v` and `w : isPropTy φ` to `Γ ++ epsCtx L'`
      have hφTy' : Deriv S false (Γ ++ epsCtx L') φ (.type v) := by
        have h := deriv_ren (renOk_append_left Γ (epsCtx L')) hφTy
        rw [ren_id] at h; exact h
      have hProp' : Deriv S false (Γ ++ epsCtx L') w (isPropTy φ) := by
        have h := deriv_ren (renOk_append_left Γ (epsCtx L')) hProp
        rw [ren_id, ren_id] at h; exact h
      have hφShiftTy : Deriv S false (EpsTy ℓ :: (Γ ++ epsCtx L')) (shift φ) (.type v) :=
        deriv_ren (σ := (· + 1)) (fun _ _ hlook => by dsimp only [lookup]; rw [hlook]; rfl) hφTy'
      -- 3. Abstract `e : EpsTy ℓ` via `.lam`
      have hLam : Deriv S false (Γ ++ epsCtx L')
          (.lam (EpsTy ℓ) (ren (swapToHead Γ.length) t))
          (.pi (EpsTy ℓ) (shift φ)) :=
        .lam (epsTy_typed ℓ) hφShiftTy dSwap
      -- 4. Eliminate `.epsExists ℓ : trunc (EpsTy ℓ)` into the hProp `φ`
      have dStep : Deriv S false (Γ ++ epsCtx L')
          (.truncElim (EpsTy ℓ) φ w (.lam (EpsTy ℓ) (ren (swapToHead Γ.length) t)) (.epsExists ℓ))
          φ :=
        .truncElim (epsTy_typed ℓ) hφTy' hProp' hLam .epsExists
      exact elimEpsCtx hΓ hφScope hφTy hProp L' _ dStep

/-- **Theorem 4a (Constructive Formal ε-Elimination):**
    Given any `Deriv S true Γ t φ` over an `eps`-free signature (`WfSig S false`) and
    an `eps`-free well-scoped context `Γ`, where `φ` is an `eps`-free hProp,
    we constructively compute an `eps`-free proof term `t'` and derivation
    `Deriv S false Γ t' φ` using only `ac + lem` (`epsExists` + `truncElim`). -/
def eps_elim_term {S : Sig} {Γ : ECtx} {t φ w : ETerm} {v : Nat}
    (hSig : WfSig S false)
    (hΓScope : WfScopeCtx Γ) (hΓFree : ctxEpsFree Γ)
    (hφFree : epsFree φ)
    (hφTy : Deriv S false Γ φ (.type v))
    (hProp : Deriv S false Γ w (isPropTy φ))
    (d : Deriv S true Γ t φ) :
    Σ t' : ETerm, Deriv S false Γ t' φ := by
  let L := derivEpsLevels d
  have hφScope : allVarsBelow Γ.length φ := (deriv_scoped hφTy hΓScope).1
  have dAbs := deriv_abs hSig L d (fun _ h => h)
  rw [absCtx_eq_self L hΓScope hΓFree, absTerm_eq_self L hφFree hφScope] at dAbs
  exact elimEpsCtx hΓScope hφScope hφTy hProp L _ dAbs

/-- **Theorem 4a (Propositional Form of Formal ε-Elimination):**
    `CcttS + eps` is conservative over `CcttS` (`ac + lem`, no global `eps`) on every
    `eps`-free hProp over an `eps`-free signature and context. -/
theorem eps_elim {S : Sig} {Γ : ECtx} {t φ w : ETerm} {v : Nat}
    (hSig : WfSig S false)
    (hΓScope : WfScopeCtx Γ) (hΓFree : ctxEpsFree Γ)
    (hφFree : epsFree φ)
    (hφTy : Deriv S false Γ φ (.type v))
    (hProp : Deriv S false Γ w (isPropTy φ))
    (d : Deriv S true Γ t φ) :
    ∃ t' : ETerm, Nonempty (Deriv S false Γ t' φ) :=
  let ⟨t', d'⟩ := eps_elim_term hSig hΓScope hΓFree hφFree hφTy hProp d
  ⟨t', ⟨d'⟩⟩

/-! ## 7. Theorem 4b: Sharpness Counterexample (Parameterless Inductive Mentioning `eps`) -/

/-- `epsBool := eps 0 uBool ∣btrue∣ : ElU uBool`. -/
def epsBool : ETerm := .app (.app (.eps 0) .uBool) (.truncIn .btrue)

/-- Concrete parameterless inductive
    `data Bad : Type 0 where mk : Path Bool epsBool btrue → Bad`.
    Its inhabitation is genuinely choice-dependent: inhabited when `eps 0 uBool ∣btrue∣ = btrue`
    and empty when `eps 0 uBool ∣btrue∣ = bfalse`. -/
def badDecl : IndDecl :=
  { name     := 0
  , level    := 0
  , ctorType := .pi (.path (.ElU .uBool) epsBool .btrue) (.indTy 0) }

def badSig : Sig := [badDecl]

/-- The `eps`-free closed hProp `∥ Bad ∥₁`. -/
def badProp : ETerm := .trunc (.indTy 0)

theorem badProp_epsFree : epsFree badProp := trivial

def badProp_typed_false : Deriv badSig false [] badProp (.type 0) :=
  .trunc (.indTy badDecl (List.Mem.head _))

def badProp_isProp_false : Deriv badSig false [] (.truncIsProp (.indTy 0)) (isPropTy badProp) :=
  .truncIsProp (.indTy badDecl (List.Mem.head _))

/- Maximum universe level used anywhere in a derivation (used for the `V.{1}` soundness model). -/
mutual
  def derivMaxLevel {S : Sig} {allowEps : Bool} {Γ : ECtx} {t A : ETerm} :
      Deriv S allowEps Γ t A → Nat
    | .var _ | .omega | .uBool | .btrue | .bfalse => 0
    | .type (u := u) => u + 1
    | .U (ℓ := ℓ) => ℓ + 1
    | .ElU (ℓ := ℓ) h => max ℓ (derivMaxLevel h)
    | .El h => derivMaxLevel h
    | .pi (u := u) (v := v) h1 h2 | .sigma (u := u) (v := v) h1 h2 =>
        max (max u v) (max (derivMaxLevel h1) (derivMaxLevel h2))
    | .lam (u := u) (v := v) h1 h2 h3 =>
        max (max u v) (max (derivMaxLevel h1) (max (derivMaxLevel h2) (derivMaxLevel h3)))
    | .app (u := u) (v := v) h1 h2 h3 h4 | .pair (u := u) (v := v) h1 h2 h3 h4 =>
        max (max u v) (max (max (derivMaxLevel h1) (derivMaxLevel h2))
                           (max (derivMaxLevel h3) (derivMaxLevel h4)))
    | .fst (u := u) (v := v) h1 h2 h3 | .snd (u := u) (v := v) h1 h2 h3 =>
        max (max u v) (max (derivMaxLevel h1) (max (derivMaxLevel h2) (derivMaxLevel h3)))
    | .path (u := u) h1 h2 h3 =>
        max u (max (derivMaxLevel h1) (max (derivMaxLevel h2) (derivMaxLevel h3)))
    | .refl (u := u) h1 h2 | .truncIn (u := u) h1 h2 =>
        max u (max (derivMaxLevel h1) (derivMaxLevel h2))
    | .transport (u := u) (v := v) h1 h2 h3 h4 h5 h6 =>
        max (max u v)
          (max (max (derivMaxLevel h1) (derivMaxLevel h2))
               (max (max (derivMaxLevel h3) (derivMaxLevel h4))
                    (max (derivMaxLevel h5) (derivMaxLevel h6))))
    | .trunc (u := u) h | .truncIsProp (u := u) h => max u (derivMaxLevel h)
    | .truncElim (u := u) (v := v) h1 h2 h3 h4 h5 =>
        max (max u v)
          (max (max (derivMaxLevel h1) (derivMaxLevel h2))
               (max (derivMaxLevel h3) (max (derivMaxLevel h4) (derivMaxLevel h5))))
    | .eps (ℓ := ℓ) _ | .epsExists (ℓ := ℓ) => ℓ + 1
    | .indTy d _ => d.level
    | .indCtor d _ h => max d.level (derivMaxLevel h)
    | .conv (u := u) h c => max u (max (derivMaxLevel h) (convMaxLevel c))

  def convMaxLevel {S : Sig} {allowEps : Bool} {Γ : ECtx} {t u A : ETerm} :
      ConvE S allowEps Γ t u A → Nat
    | .refl h => derivMaxLevel h
    | .symm c => convMaxLevel c
    | .trans c1 c2 => max (convMaxLevel c1) (convMaxLevel c2)
    | .conv_ty (k := k) c1 c2 => max k (max (convMaxLevel c1) (convMaxLevel c2))
    | .beta_pi (u := u) (v := v) h1 h2 h3 h4
    | .beta_fst (u := u) (v := v) h1 h2 h3 h4
    | .beta_snd (u := u) (v := v) h1 h2 h3 h4
    | .beta_transport (u := u) (v := v) h1 h2 h3 h4 =>
        max (max u v) (max (max (derivMaxLevel h1) (derivMaxLevel h2))
                           (max (derivMaxLevel h3) (derivMaxLevel h4)))
    | .pi_eta (u := u) (v := v) h1 h2 h3 | .sigma_eta (u := u) (v := v) h1 h2 h3 =>
        max (max u v) (max (derivMaxLevel h1) (max (derivMaxLevel h2) (derivMaxLevel h3)))
    | .cong_pi (u := u) (v := v) c1 c2 | .cong_sigma (u := u) (v := v) c1 c2 =>
        max (max u v) (max (convMaxLevel c1) (convMaxLevel c2))
    | .cong_ElU (ℓ := ℓ) c | .cong_trunc (u := ℓ) c => max ℓ (convMaxLevel c)
    | .cong_path (u := u) c1 c2 c3 =>
        max u (max (convMaxLevel c1) (max (convMaxLevel c2) (convMaxLevel c3)))
    | .cong_app (u := u) (v := v) h1 h2 c1 c2 =>
        max (max u v) (max (max (derivMaxLevel h1) (derivMaxLevel h2))
                           (max (convMaxLevel c1) (convMaxLevel c2)))
end

/-- `epsBool : ElU uBool` is derivable in `badSig` (in any context `Γ`) when `allowEps = true` (at level `≤ 1`). -/
def epsBool_typed (Γ : ECtx := []) : Deriv badSig true Γ epsBool (.ElU .uBool) := by
  have hU0 : Deriv badSig true Γ (.U 0) (.type 1) := .U
  have hElU0 : Deriv badSig true (.U 0 :: Γ) (.ElU (.var 0)) (.type 0) := .ElU (.var rfl)
  have hTr0 : Deriv badSig true (.U 0 :: Γ) (.trunc (.ElU (.var 0))) (.type 0) := .trunc hElU0
  have hElU1 : Deriv badSig true (.trunc (.ElU (.var 0)) :: .U 0 :: Γ) (.ElU (.var 1)) (.type 0) :=
    .ElU (.var rfl)
  have hBody : Deriv badSig true (.U 0 :: Γ)
      (.pi (.trunc (.ElU (.var 0))) (.ElU (.var 1))) (.type 0) :=
    .pi hTr0 hElU1
  have hApp1 : Deriv badSig true Γ (.app (.eps 0) .uBool)
      (.pi (.trunc (.ElU .uBool)) (.ElU .uBool)) :=
    .app hU0 hBody (.eps rfl) .uBool
  have hBoolTy : Deriv badSig true Γ (.ElU .uBool) (.type 0) := .ElU .uBool
  have hTrBool : Deriv badSig true Γ (.trunc (.ElU .uBool)) (.type 0) := .trunc hBoolTy
  have hCod : Deriv badSig true (.trunc (.ElU .uBool) :: Γ) (.ElU .uBool) (.type 0) := .ElU .uBool
  have hArg : Deriv badSig true Γ (.truncIn .btrue) (.trunc (.ElU .uBool)) :=
    .truncIn hBoolTy .btrue
  exact .app hTrBool hCod hApp1 hArg

def badDecl_ctorType_typed (Γ : ECtx := []) : Deriv badSig true Γ badDecl.ctorType (.type 0) :=
  .pi (.path (.ElU .uBool) (epsBool_typed Γ) .btrue) (.indTy badDecl (List.Mem.head _))

def badSig_wf_true : WfSig badSig true := by
  intro d hd
  by_cases h : d = badDecl
  · subst h; exact badDecl_ctorType_typed []
  · exact False.elim (by cases hd with | head => exact h rfl | tail _ h' => cases h')

/-- `badSig` is NOT well-formed without `eps`, and `indCtor 0` is untypable in
    `Deriv badSig false` at ANY universe level! -/
theorem badDecl_not_epsFree : ¬ epsFree badDecl.ctorType := by
  intro h
  exact h.1.2.1.1.1

theorem badSig_not_wf_false : ¬ Nonempty (WfSig badSig false) := by
  rintro ⟨hSig⟩
  exact badDecl_not_epsFree (wfSig_false_implies_sigEpsFree hSig badDecl (List.Mem.head _))

private theorem badCtor_untypable_aux {Γ : ECtx} {t A : ETerm}
    (d : Deriv badSig false Γ t A) (ht : t = .indCtor 0) : False := by
  match d with
  | .indCtor d' hmem hctor =>
    cases hmem with
    | head => exact badDecl_not_epsFree (deriv_false_epsFree hctor trivial).1
    | tail _ h => cases h
  | .conv h' _ => exact badCtor_untypable_aux h' ht
  | .var _ | .type | .U | .ElU _ | .omega | .El _ | .uBool | .btrue | .bfalse
  | .pi _ _ | .lam _ _ _ | .app _ _ _ _ | .sigma _ _ | .pair _ _ _ _
  | .fst _ _ _ | .snd _ _ _ | .path _ _ _ | .refl _ _ | .transport _ _ _ _ _ _
  | .trunc _ | .truncIn _ _ | .truncIsProp _ | .truncElim _ _ _ _ _
  | .eps _ | .epsExists | .indTy _ _ => cases ht

theorem badCtor_untypable_without_eps {Γ : ECtx} {A : ETerm} :
    ¬ Nonempty (Deriv badSig false Γ (.indCtor 0) A) :=
  fun ⟨d⟩ => badCtor_untypable_aux d rfl

/-- Condition asserting that `eps 0` chooses `btrue` on `Bool`. -/
def badCond : ETerm := .path (.ElU .uBool) epsBool .btrue

/-- Under `epsBool = btrue`, `badProp := ∥ Bad ∥₁` is derivable in `badSig` with `allowEps = true`
    (finite footprint `[0]`, max level `≤ 1`). -/
def badProofTerm : ETerm :=
  .truncIn (.app (.indCtor 0) (.var 0))

def badProof : Deriv badSig true [badCond] badProofTerm badProp := by
  have hPathTy : Deriv badSig true [badCond] (.path (.ElU .uBool) epsBool .btrue) (.type 0) :=
    .path (.ElU .uBool) (epsBool_typed [badCond]) .btrue
  have hInd : Deriv badSig true [.path (.ElU .uBool) epsBool .btrue, badCond] (.indTy 0) (.type 0) :=
    .indTy badDecl (List.Mem.head _)
  have hCtor : Deriv badSig true [badCond] (.indCtor 0) badDecl.ctorType :=
    .indCtor badDecl (List.Mem.head _) (badDecl_ctorType_typed [])
  have hVar : Deriv badSig true [badCond] (.var 0) (.path (.ElU .uBool) epsBool .btrue) :=
    .var (by rfl)
  have hBad : Deriv badSig true [badCond] (.app (.indCtor 0) (.var 0)) (.indTy 0) :=
    .app hPathTy hInd hCtor hVar
  exact .truncIn (.indTy badDecl (List.Mem.head _)) hBad

theorem badProof_maxLevel_le_one : derivMaxLevel badProof ≤ 1 := by
  decide +kernel

/-! ### Two ZFC Soundness Models `ℳ_true` and `ℳ_false` of `Deriv badSig allowEps` (at levels `≤ 1`)

We interpret `Deriv badSig allowEps` (for BOTH `allowEps = true` and `allowEps = false`,
with `derivMaxLevel ≤ 1`) into `NonConservativity.W := IterSet.V.{1}`, parameterized by
`chooseTrue : Bool`:
- `eps 0` ↦ `epsChoice chooseTrue`, which returns `v1` (`btrue`) on `vBoolSet` when
  `chooseTrue = true`, and `v0` (`bfalse`) on `vBoolSet` when `chooseTrue = false`,
  and uses `Classical.choose` on all other inhabited small sets;
- `indTy 0` (`Bad`) ↦ `if chooseTrue then vUnitSet else V.empty`;
- `indCtor 0` (`mk`) ↦ `vFun (ePath v1 v1) (fun _ => v0)` when `chooseTrue = true`
  (sound since `evalE true ρ epsBool = v1`), and `vFun (ePath v0 v1) (fun _ => V.empty)`
  when `chooseTrue = false` (vacuously sound since `evalE false ρ epsBool = v0 ≠ v1`!).

Thus BOTH `ℳ_true` and `ℳ_false` validate `Deriv badSig true` (at level `≤ 1`), while:
- `ℳ_true  ⊨ ∥ Bad ∥₁` (inhabited by `v0`),
- `ℳ_false ⊨ ¬ ∥ Bad ∥₁` (empty!).
This proves `∥ Bad ∥₁` is genuinely choice-dependent (neither provable nor refutable
in `Deriv badSig true` or `Deriv badSig false` at level `≤ 1`, and inhabited iff
`eps 0 uBool ∣btrue∣ = btrue`).
-/

section BadModel

open IterSet NonConservativity

/-- Untagged small-set universe `Type 0` in `W := IterSet.V.{1}`. -/
noncomputable def eType0 : W := vSetOf V.{0} (fun x => liftV x)

theorem mem_eType0_iff {S : W} : V.mem S eType0 ↔ SmallSet S := by
  dsimp only [eType0, SmallSet]
  rw [mem_vSetOf]

private theorem ePrfSet_eq_iff {p x : W} :
    V.mem x (vPrfSet p) ↔ p = v1 ∧ x = v0 := by
  unfold vPrfSet
  by_cases h : p = v1
  · rw [if_pos h, mem_vUnitSet]
    exact ⟨fun hx => ⟨h, hx⟩, fun ⟨_, hx⟩ => hx⟩
  · rw [if_neg h]
    exact ⟨fun hx => False.elim (V.not_mem_empty _ hx), fun ⟨hp, _⟩ => False.elim (h hp)⟩

/-- Truncation set: `{v0}` if `S` is inhabited, `∅` if `S` is empty. -/
noncomputable def eTrunc (S : W) : W :=
  letI := Classical.propDecidable
  vPrfSet (if ∃ x, V.mem x S then v1 else v0)

theorem mem_eTrunc_iff {S x : W} :
    V.mem x (eTrunc S) ↔ (∃ a, V.mem a S) ∧ x = v0 := by
  dsimp only [eTrunc]
  rw [ePrfSet_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hex : ∃ a, V.mem a S
    · exact ⟨hex, h2⟩
    · rw [if_neg hex] at h1; exact False.elim (v0_ne_v1 h1)
  · rintro ⟨hex, h2⟩
    rw [if_pos hex]; exact ⟨rfl, h2⟩

theorem smallSet_eTrunc (S : W) : SmallSet (eTrunc S) :=
  smallSet_prf _

/-- Equality/path set: `{v0}` if `a = b`, `∅` otherwise. -/
noncomputable def ePath (a b : W) : W :=
  letI := Classical.propDecidable
  vPrfSet (if a = b then v1 else v0)

theorem mem_ePath_iff {a b x : W} :
    V.mem x (ePath a b) ↔ a = b ∧ x = v0 := by
  dsimp only [ePath]
  rw [ePrfSet_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases heq : a = b
    · exact ⟨heq, h2⟩
    · rw [if_neg heq] at h1; exact False.elim (v0_ne_v1 h1)
  · rintro ⟨heq, h2⟩
    rw [if_pos heq]; exact ⟨rfl, h2⟩

theorem smallSet_ePath (a b : W) : SmallSet (ePath a b) :=
  smallSet_prf _

/-- Choice function `eps 0` parameterized by its value on `Bool`:
    `v1` (`btrue`) when `ct = true`, `v0` (`bfalse`) when `ct = false`. -/
noncomputable def epsChoice (ct : Bool) : W :=
  vFun eType0 (fun A => vFun (eTrunc A) (fun _ =>
    letI := Classical.propDecidable
    if A = vBoolSet then (match ct with | true => v1 | false => v0)
    else if h : ∃ x, V.mem x A then Classical.choose h else V.empty))

/-- Total denotational evaluator for `ETerm` in `W := IterSet.V.{1}`, parameterized by
    `ct : Bool` (`ct = true` models `ℳ_true` where `epsBool = btrue` and `Bad = {v0}`;
    `ct = false` models `ℳ_false` where `epsBool = bfalse` and `Bad = ∅`). -/
noncomputable def evalE (ct : Bool) (ρ : Nat → W) : ETerm → W
  | .var x => ρ x
  | .type 0 => eType0
  | .type _ => V.empty
  | .U 0 => eType0
  | .U _ => V.empty
  | .ElU A => evalE ct ρ A
  | .omega => vPropSet
  | .El p => vPrfSet (evalE ct ρ p)
  | .uBool => vBoolSet
  | .btrue => v1
  | .bfalse => v0
  | .pi A B => vPi (evalE ct ρ A) (fun x => evalE ct (envCons x ρ) B)
  | .lam A b => vFun (evalE ct ρ A) (fun x => evalE ct (envCons x ρ) b)
  | .app f a => vApp (evalE ct ρ f) (evalE ct ρ a)
  | .sigma A B => vSigma (evalE ct ρ A) (fun x => evalE ct (envCons x ρ) B)
  | .pair a b => kpair (evalE ct ρ a) (evalE ct ρ b)
  | .fst p => kFst (evalE ct ρ p)
  | .snd p => kSnd (evalE ct ρ p)
  | .path _ a b => ePath (evalE ct ρ a) (evalE ct ρ b)
  | .refl _ _ => v0
  | .transport _ _ _ _ _ u => evalE ct ρ u
  | .trunc A => eTrunc (evalE ct ρ A)
  | .truncIn _ => v0
  | .truncIsProp A => vFun (eTrunc (evalE ct ρ A)) (fun _ => vFun (eTrunc (evalE ct ρ A)) (fun _ => v0))
  | .truncElim A _ _ f _ =>
      letI := Classical.propDecidable
      if h : ∃ a, V.mem a (evalE ct ρ A) then vApp (evalE ct ρ f) (Classical.choose h) else V.empty
  | .eps 0 => epsChoice ct
  | .eps _ => V.empty
  | .epsExists _ => v0
  | .indTy 0 => if ct then vUnitSet else V.empty
  | .indTy _ => V.empty
  | .indCtor 0 => if ct then vFun (ePath v1 v1) (fun _ => v0) else vFun (ePath v0 v1) (fun _ => V.empty)
  | .indCtor _ => V.empty

theorem evalE_ext (ct : Bool) {ρ₁ ρ₂ : Nat → W} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t, evalE ct ρ₁ t = evalE ct ρ₂ t
  | .var x => h x
  | .type u => by cases u <;> rfl
  | .U ℓ => by cases ℓ <;> rfl
  | .omega | .uBool | .btrue | .bfalse | .refl _ _ | .truncIn _ | .epsExists _ => rfl
  | .eps ℓ => by cases ℓ <;> rfl
  | .indTy n => by cases n <;> rfl
  | .indCtor n => by cases n <;> rfl
  | .ElU A => evalE_ext ct h A
  | .El p => congrArg vPrfSet (evalE_ext ct h p)
  | .pi A B => by
      dsimp only [evalE]
      rw [evalE_ext ct h A]
      apply vPi_ext; intro x _
      apply evalE_ext ct; intro n; cases n with | zero => rfl | succ k => exact h k
  | .lam A b => by
      dsimp only [evalE]
      rw [evalE_ext ct h A]
      have hb : (fun x => evalE ct (envCons x ρ₁) b) = (fun x => evalE ct (envCons x ρ₂) b) :=
        funext fun x => evalE_ext ct (ρ₁ := envCons x ρ₁) (ρ₂ := envCons x ρ₂)
          (fun | 0 => rfl | n + 1 => h n) b
      rw [hb]
  | .app f a => congrArg₂ vApp (evalE_ext ct h f) (evalE_ext ct h a)
  | .sigma A B => by
      dsimp only [evalE]
      rw [evalE_ext ct h A]
      apply vSigma_ext; intro x _
      apply evalE_ext ct; intro n; cases n with | zero => rfl | succ k => exact h k
  | .pair a b => congrArg₂ kpair (evalE_ext ct h a) (evalE_ext ct h b)
  | .fst p => congrArg kFst (evalE_ext ct h p)
  | .snd p => congrArg kSnd (evalE_ext ct h p)
  | .path _ a b => congrArg₂ ePath (evalE_ext ct h a) (evalE_ext ct h b)
  | .transport _ _ _ _ _ u => evalE_ext ct h u
  | .trunc A => congrArg eTrunc (evalE_ext ct h A)
  | .truncIsProp A => by
      dsimp only [evalE]; rw [evalE_ext ct h A]
  | .truncElim A _ _ f _ => by
      dsimp only [evalE]; rw [evalE_ext ct h A, evalE_ext ct h f]

theorem evalE_ren (ct : Bool) (σ : Nat → Nat) :
    ∀ (t : ETerm) (ρ : Nat → W), evalE ct ρ (ren σ t) = evalE ct (fun x => ρ (σ x)) t := by
  intro t
  induction t generalizing σ with
  | var x => intro ρ; rfl
  | type u => intro _; cases u <;> rfl
  | U ℓ => intro _; cases ℓ <;> rfl
  | omega | uBool | btrue | bfalse | refl _ _ | truncIn _ | epsExists _ => intro _; rfl
  | eps ℓ => intro _; cases ℓ <;> rfl
  | indTy n => intro _; cases n <;> rfl
  | indCtor n => intro _; cases n <;> rfl
  | ElU A ih => intro ρ; exact ih σ ρ
  | El p ih => intro ρ; exact congrArg vPrfSet (ih σ ρ)
  | pi A B ihA ihB =>
    intro ρ; dsimp only [ren, evalE]; rw [ihA]
    apply vPi_ext; intro x _
    rw [ihB]; apply evalE_ext ct; intro n; cases n <;> rfl
  | lam A b ihA ihb =>
    intro ρ; dsimp only [ren, evalE]; rw [ihA]
    have hb : (fun x => evalE ct (envCons x ρ) (ren (liftRen σ) b)) =
        (fun x => evalE ct (envCons x (fun y => ρ (σ y))) b) := funext fun x => by
      rw [ihb]; apply evalE_ext ct; intro n; cases n <;> rfl
    rw [hb]
  | app f a ihf iha => intro ρ; exact congrArg₂ vApp (ihf σ ρ) (iha σ ρ)
  | sigma A B ihA ihB =>
    intro ρ; dsimp only [ren, evalE]; rw [ihA]
    apply vSigma_ext; intro x _
    rw [ihB]; apply evalE_ext ct; intro n; cases n <;> rfl
  | pair a b iha ihb => intro ρ; exact congrArg₂ kpair (iha σ ρ) (ihb σ ρ)
  | fst p ih => intro ρ; exact congrArg kFst (ih σ ρ)
  | snd p ih => intro ρ; exact congrArg kSnd (ih σ ρ)
  | path _ a b _ iha ihb => intro ρ; exact congrArg₂ ePath (iha σ ρ) (ihb σ ρ)
  | transport _ _ _ _ _ u _ _ _ _ _ ihu => intro ρ; exact ihu σ ρ
  | trunc A ih => intro ρ; exact congrArg eTrunc (ih σ ρ)
  | truncIsProp A ih => intro ρ; dsimp only [ren, evalE]; rw [ih]
  | truncElim A _ _ f _ ihA _ _ ihf _ =>
    intro ρ; dsimp only [ren, evalE]; rw [ihA, ihf]

theorem evalE_shift (ct : Bool) (x : W) (ρ : Nat → W) (t : ETerm) :
    evalE ct (envCons x ρ) (shift t) = evalE ct ρ t := by
  dsimp only [shift]; rw [evalE_ren]; rfl

theorem evalE_subst (ct : Bool) (σ : Nat → ETerm) :
    ∀ (t : ETerm) (ρ : Nat → W), evalE ct ρ (subst σ t) = evalE ct (fun x => evalE ct ρ (σ x)) t := by
  intro t
  induction t generalizing σ with
  | var x => intro ρ; rfl
  | type u => intro _; cases u <;> rfl
  | U ℓ => intro _; cases ℓ <;> rfl
  | omega | uBool | btrue | bfalse | refl _ _ | truncIn _ | epsExists _ => intro _; rfl
  | eps ℓ => intro _; cases ℓ <;> rfl
  | indTy n => intro _; cases n <;> rfl
  | indCtor n => intro _; cases n <;> rfl
  | ElU A ih => intro ρ; exact ih σ ρ
  | El p ih => intro ρ; exact congrArg vPrfSet (ih σ ρ)
  | pi A B ihA ihB =>
    intro ρ; dsimp only [subst, evalE]; rw [ihA]
    apply vPi_ext; intro x _
    rw [ihB]; apply evalE_ext ct; intro n; cases n with | zero => rfl | succ k => exact evalE_shift ct x ρ (σ k)
  | lam A b ihA ihb =>
    intro ρ; dsimp only [subst, evalE]; rw [ihA]
    have hb : (fun x => evalE ct (envCons x ρ) (subst (liftSub σ) b)) =
        (fun x => evalE ct (envCons x (fun y => evalE ct ρ (σ y))) b) := funext fun x => by
      rw [ihb]; apply evalE_ext ct; intro n; cases n with | zero => rfl | succ k => exact evalE_shift ct x ρ (σ k)
    rw [hb]
  | app f a ihf iha => intro ρ; exact congrArg₂ vApp (ihf σ ρ) (iha σ ρ)
  | sigma A B ihA ihB =>
    intro ρ; dsimp only [subst, evalE]; rw [ihA]
    apply vSigma_ext; intro x _
    rw [ihB]; apply evalE_ext ct; intro n; cases n with | zero => rfl | succ k => exact evalE_shift ct x ρ (σ k)
  | pair a b iha ihb => intro ρ; exact congrArg₂ kpair (iha σ ρ) (ihb σ ρ)
  | fst p ih => intro ρ; exact congrArg kFst (ih σ ρ)
  | snd p ih => intro ρ; exact congrArg kSnd (ih σ ρ)
  | path _ a b _ iha ihb => intro ρ; exact congrArg₂ ePath (iha σ ρ) (ihb σ ρ)
  | transport _ _ _ _ _ u _ _ _ _ _ ihu => intro ρ; exact ihu σ ρ
  | trunc A ih => intro ρ; exact congrArg eTrunc (ih σ ρ)
  | truncIsProp A ih => intro ρ; dsimp only [subst, evalE]; rw [ih]
  | truncElim A _ _ f _ ihA _ _ ihf _ =>
    intro ρ; dsimp only [subst, evalE]; rw [ihA, ihf]

theorem evalE_subst0 (ct : Bool) (ρ : Nat → W) (a t : ETerm) :
    evalE ct ρ (subst0 a t) = evalE ct (envCons (evalE ct ρ a) ρ) t := by
  dsimp only [subst0]; rw [evalE_subst]
  apply evalE_ext ct; intro n; cases n <;> rfl

/-- Semantic membership for `Deriv badSig allowEps` at levels `≤ 1` in model `ℳ_ct`:
    - If `A = .type 1`, `t` can be ANY set in `W` (representing `Type 1`),
    - Otherwise, `V.mem (evalE ct ρ t) (evalE ct ρ A)`. -/
def EMemSem (ct : Bool) (ρ : Nat → W) (t A : ETerm) : Prop :=
  A = .type 1 ∨ (A ≠ .type 1 ∧ V.mem (evalE ct ρ t) (evalE ct ρ A))

def EWfCtx (Γ : ECtx) : Prop :=
  ∀ x A, lookup Γ x = some A → A ≠ .type 1

def EEnvOk (ct : Bool) (ρ : Nat → W) (Γ : ECtx) : Prop :=
  ∀ x A, lookup Γ x = some A → V.mem (ρ x) (evalE ct ρ A)

theorem eMemSem_mk {ct ρ t A} (h : V.mem (evalE ct ρ t) (evalE ct ρ A)) : EMemSem ct ρ t A := by
  by_cases h1 : A = .type 1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h⟩

theorem eMemSem_of_ne {ct ρ t A} (hne : A ≠ .type 1) (h : EMemSem ct ρ t A) :
    V.mem (evalE ct ρ t) (evalE ct ρ A) := by
  rcases h with rfl | ⟨_, hm⟩
  · exact False.elim (hne rfl)
  · exact hm

theorem eMemSem_small {ct ρ t u} (_hu : u ≤ 1) (h : EMemSem ct ρ t (.type u)) (hu0 : u = 0) :
    SmallSet (evalE ct ρ t) := by
  subst hu0
  have hm := eMemSem_of_ne (by intro hc; cases hc) h
  dsimp only [evalE] at hm
  exact mem_eType0_iff.mp hm

theorem eWfCtx_cons {Γ A} (hΓ : EWfCtx Γ) (hA : A ≠ .type 1) : EWfCtx (A :: Γ) := by
  intro x B hlook
  cases x with
  | zero =>
    dsimp only [lookup] at hlook; cases hlook
    intro hc; cases A <;> cases hc; exact hA rfl
  | succ n =>
    dsimp only [lookup] at hlook
    cases hn : lookup Γ n with
    | none => rw [hn] at hlook; cases hlook
    | some B' =>
      rw [hn] at hlook; cases hlook
      intro hc; cases B' <;> cases hc; exact hΓ n (.type 1) hn rfl

theorem eEnvOk_cons {ct ρ Γ A x} (hρ : EEnvOk ct ρ Γ) (hx : V.mem x (evalE ct ρ A)) :
    EEnvOk ct (envCons x ρ) (A :: Γ) := by
  intro n B hlook
  cases n with
  | zero =>
    dsimp only [lookup] at hlook; cases hlook
    dsimp only [envCons]; rw [evalE_shift]; exact hx
  | succ k =>
    dsimp only [lookup] at hlook
    cases hk : lookup Γ k with
    | none => rw [hk] at hlook; cases hlook
    | some B' =>
      rw [hk] at hlook; cases hlook
      dsimp only [envCons]; rw [evalE_shift]; exact hρ k B' hk

theorem subst0_eNe_type1 {a B : ETerm} (ha : a ≠ .type 1) (hB : B ≠ .type 1) :
    subst0 a B ≠ .type 1 := by
  intro hc
  cases B with
  | var x => cases x with | zero => exact ha hc | succ _ => cases hc
  | type u => exact hB hc
  | _ => cases hc

mutual
  theorem deriv_ne_type1 {allowEps : Bool} {Γ t A} (d : Deriv badSig allowEps Γ t A)
      (hlev : derivMaxLevel d ≤ 1) (hΓ : EWfCtx Γ) : t ≠ .type 1 := by
    match d with
    | .var _ =>
      intro hc; cases hc
    | .type (u := u) =>
      dsimp only [derivMaxLevel] at hlev
      intro hc; cases hc
      exact Nat.not_succ_le_self 1 hlev
    | .conv h' _ =>
      exact deriv_ne_type1 h' (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hlev) hΓ
    | .U | .ElU _ | .omega | .El _ | .uBool | .btrue | .bfalse
    | .pi _ _ | .lam _ _ _ | .app _ _ _ _ | .sigma _ _ | .pair _ _ _ _
    | .fst _ _ _ | .snd _ _ _ | .path _ _ _ | .refl _ _ | .transport _ _ _ _ _ _
    | .trunc _ | .truncIn _ _ | .truncIsProp _ | .truncElim _ _ _ _ _
    | .eps _ | .epsExists | .indTy _ _ | .indCtor _ _ _ =>
      intro hc; cases hc

  theorem conv_ne_type1 {allowEps : Bool} {Γ t u A} (c : ConvE badSig allowEps Γ t u A)
      (hlev : convMaxLevel c ≤ 1) (hΓ : EWfCtx Γ) : t ≠ .type 1 ∧ u ≠ .type 1 := by
    match c with
    | .refl h =>
      have hn := deriv_ne_type1 h hlev hΓ; exact ⟨hn, hn⟩
    | .symm h =>
      have ⟨h1, h2⟩ := conv_ne_type1 h hlev hΓ; exact ⟨h2, h1⟩
    | .trans h1 h2 =>
      have ⟨ht, _⟩ := conv_ne_type1 h1 (Nat.le_trans (Nat.le_max_left _ _) hlev) hΓ
      have ⟨_, hv⟩ := conv_ne_type1 h2 (Nat.le_trans (Nat.le_max_right _ _) hlev) hΓ
      exact ⟨ht, hv⟩
    | .conv_ty h1 _ =>
      exact conv_ne_type1 h1 (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hlev) hΓ
    | .beta_pi hA _ hb ha =>
      have hlev' := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hA_ne := deriv_ne_type1 hA (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hlev')) hΓ
      have hb_ne := deriv_ne_type1 hb (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) (eWfCtx_cons hΓ hA_ne)
      have ha_ne := deriv_ne_type1 ha (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) hΓ
      exact ⟨(by intro hc; cases hc), subst0_eNe_type1 ha_ne hb_ne⟩
    | .pi_eta _ _ hf =>
      have hlev' := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hf_ne := deriv_ne_type1 hf (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) hΓ
      exact ⟨(by intro hc; cases hc), hf_ne⟩
    | .beta_fst _ _ ha _ =>
      have hlev' := Nat.le_trans (Nat.le_max_right _ _) hlev
      have ha_ne := deriv_ne_type1 ha (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) hΓ
      exact ⟨(by intro hc; cases hc), ha_ne⟩
    | .beta_snd _ _ _ hb =>
      have hlev' := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hb_ne := deriv_ne_type1 hb (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) hΓ
      exact ⟨(by intro hc; cases hc), hb_ne⟩
    | .sigma_eta _ _ hp =>
      have hlev' := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hp_ne := deriv_ne_type1 hp (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) hΓ
      exact ⟨(by intro hc; cases hc), hp_ne⟩
    | .beta_transport _ _ _ hu =>
      have hlev' := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hu_ne := deriv_ne_type1 hu (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev')) hΓ
      exact ⟨(by intro hc; cases hc), hu_ne⟩
    | .cong_pi _ _ | .cong_sigma _ _ | .cong_ElU _ | .cong_path _ _ _
    | .cong_trunc _ | .cong_app _ _ _ _ =>
      exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
end

/-- `epsChoice ct` is a genuine member of `EpsTy 0` for BOTH `ct = true` and `ct = false`! -/
theorem epsChoice_mem_epsTy0 (ct : Bool) (ρ : Nat → W) :
    V.mem (epsChoice ct) (evalE ct ρ (EpsTy 0)) := by
  dsimp only [EpsTy, evalE, epsChoice]
  rw [mem_vPi_iff]
  refine ⟨_, fun A _ => ?_, rfl⟩
  dsimp only [envCons]
  rw [mem_vPi_iff]
  refine ⟨_, fun t ht => ?_, rfl⟩
  dsimp only [envCons]
  by_cases hB : A = vBoolSet
  · rw [if_pos hB, hB, vBoolSet, mem_vUpair]
    cases ct
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [if_neg hB]
    have ⟨hex, _⟩ := mem_eTrunc_iff.mp ht
    rw [dif_pos hex]
    exact Classical.choose_spec hex

theorem epsTy0_inhabited (ct : Bool) (ρ : Nat → W) : ∃ f, V.mem f (evalE ct ρ (EpsTy 0)) :=
  ⟨epsChoice ct, epsChoice_mem_epsTy0 ct ρ⟩

/-- Exact denotation of `epsBool := eps 0 uBool ∣btrue∣` in `ℳ_ct`:
    `v1` (`btrue`) in `ℳ_true`, and `v0` (`bfalse`) in `ℳ_false`! -/
theorem evalE_epsBool (ct : Bool) (ρ : Nat → W) :
    evalE ct ρ epsBool = if ct then v1 else v0 := by
  dsimp only [epsBool, evalE, epsChoice]
  have hBoolMem : V.mem vBoolSet eType0 := mem_eType0_iff.mpr smallSet_bool
  rw [vApp_vFun hBoolMem]
  have hTrMem : V.mem v0 (eTrunc vBoolSet) :=
    mem_eTrunc_iff.mpr ⟨⟨v1, by rw [vBoolSet, mem_vUpair]; exact Or.inr rfl⟩, rfl⟩
  rw [vApp_vFun hTrMem, if_pos rfl]
  cases ct <;> rfl

/-- Helper: `SmallSet S` gives `EMemSem ct ρ t (.type u)` whenever `u ≤ 1` and `u = 0 → SmallSet (evalE ct ρ t)`. -/
private theorem eMemSem_type {ct ρ t u} (hu : u ≤ 1) (h0 : u = 0 → SmallSet (evalE ct ρ t)) :
    EMemSem ct ρ t (.type u) := by
  cases u with
  | zero => exact Or.inr ⟨(by intro hc; cases hc), mem_eType0_iff.mpr (h0 rfl)⟩
  | succ k =>
    cases k with
    | zero => exact Or.inl rfl
    | succ m => exact False.elim (Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ hu))

/- Soundness of `Deriv badSig allowEps` (at levels `≤ 1`) in BOTH `ℳ_true` and `ℳ_false`! -/
mutual
  theorem soundness_badModel (ct : Bool) {allowEps : Bool} {Γ t A} (d : Deriv badSig allowEps Γ t A)
      (hlev : derivMaxLevel d ≤ 1) (hΓ : EWfCtx Γ) {ρ : Nat → W} (hρ : EEnvOk ct ρ Γ) :
      EMemSem ct ρ t A := by
    match d with
    | .var hlook => exact eMemSem_mk (hρ _ _ hlook)
    | .type (u := u) =>
      dsimp only [derivMaxLevel] at hlev
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hlev)
      subst hu0; exact Or.inl rfl
    | .U (ℓ := ℓ) =>
      dsimp only [derivMaxLevel] at hlev
      have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hlev)
      subst hℓ0; exact Or.inl rfl
    | .ElU (ℓ := ℓ) hA =>
      dsimp only [derivMaxLevel] at hlev
      have hℓ : ℓ ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hlev
      have hAlev : derivMaxLevel hA ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAm := soundness_badModel ct hA hAlev hΓ hρ
      apply eMemSem_type hℓ
      intro hℓ0; subst hℓ0
      have hm := eMemSem_of_ne (by intro hc; cases hc) hAm
      dsimp only [evalE] at hm ⊢
      exact mem_eType0_iff.mp hm
    | .omega =>
      apply eMemSem_type (Nat.zero_le 1); intro _; exact smallSet_bool
    | .El _ =>
      apply eMemSem_type (Nat.zero_le 1); intro _; exact smallSet_prf _
    | .uBool =>
      apply eMemSem_mk; dsimp only [evalE]; exact mem_eType0_iff.mpr smallSet_bool
    | .btrue =>
      apply eMemSem_mk; dsimp only [evalE]; rw [vBoolSet, mem_vUpair]; exact Or.inr rfl
    | .bfalse =>
      apply eMemSem_mk; dsimp only [evalE]; rw [vBoolSet, mem_vUpair]; exact Or.inl rfl
    | .pi (u := u) (v := v) hA hB =>
      dsimp only [derivMaxLevel] at hlev
      have huv : max u v ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hlev
      have hu : u ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) huv
      have hv : v ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) huv
      have hAlev : derivMaxLevel hA ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)
      have hBlev : derivMaxLevel hB ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)
      have hA_ne := deriv_ne_type1 hA hAlev hΓ
      apply eMemSem_type huv
      intro hmax0
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero (hmax0 ▸ Nat.le_max_left u v)
      have hv0 : v = 0 := Nat.eq_zero_of_le_zero (hmax0 ▸ Nat.le_max_right u v)
      dsimp only [evalE]
      apply smallSet_pi (eMemSem_small hu (soundness_badModel ct hA hAlev hΓ hρ) hu0)
      intro x hx
      exact eMemSem_small hv (soundness_badModel ct hB hBlev (eWfCtx_cons hΓ hA_ne) (eEnvOk_cons hρ hx)) hv0
    | .lam (b := b) hA hB hb =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) h1
      have hBlev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have hblev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have hA_ne := deriv_ne_type1 hA hAlev hΓ
      have hB_ne := deriv_ne_type1 hB hBlev (eWfCtx_cons hΓ hA_ne)
      apply eMemSem_mk; dsimp only [evalE]; rw [mem_vPi_iff]
      refine ⟨fun x => evalE ct (envCons x ρ) b, fun x hx => ?_, rfl⟩
      exact eMemSem_of_ne hB_ne (soundness_badModel ct hb hblev (eWfCtx_cons hΓ hA_ne) (eEnvOk_cons hρ hx))
    | .app hA _ hf ha =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h1)
      have hflev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have halev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have hA_ne := deriv_ne_type1 hA hAlev hΓ
      have hfm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hf hflev hΓ hρ)
      have ham := eMemSem_of_ne hA_ne (soundness_badModel ct ha halev hΓ hρ)
      dsimp only [evalE] at hfm; rw [mem_vPi_iff] at hfm
      rcases hfm with ⟨g, hg, hfeq⟩
      apply eMemSem_mk; dsimp only [evalE]; rw [hfeq, vApp_vFun ham, evalE_subst0]
      exact hg _ ham
    | .sigma (u := u) (v := v) hA hB =>
      dsimp only [derivMaxLevel] at hlev
      have huv : max u v ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hlev
      have hu : u ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) huv
      have hv : v ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) huv
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)
      have hBlev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)
      have hA_ne := deriv_ne_type1 hA hAlev hΓ
      apply eMemSem_type huv
      intro hmax0
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero (hmax0 ▸ Nat.le_max_left u v)
      have hv0 : v = 0 := Nat.eq_zero_of_le_zero (hmax0 ▸ Nat.le_max_right u v)
      dsimp only [evalE]
      apply smallSet_sigma (eMemSem_small hu (soundness_badModel ct hA hAlev hΓ hρ) hu0)
      intro x hx
      exact eMemSem_small hv (soundness_badModel ct hB hBlev (eWfCtx_cons hΓ hA_ne) (eEnvOk_cons hρ hx)) hv0
    | .pair hA hB ha hb =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h1)
      have hBlev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) h1)
      have halev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have hblev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have hA_ne := deriv_ne_type1 hA hAlev hΓ
      have hB_ne := deriv_ne_type1 hB hBlev (eWfCtx_cons hΓ hA_ne)
      have ha_ne := deriv_ne_type1 ha halev hΓ
      have ham := eMemSem_of_ne hA_ne (soundness_badModel ct ha halev hΓ hρ)
      have hbm := eMemSem_of_ne (subst0_eNe_type1 ha_ne hB_ne) (soundness_badModel ct hb hblev hΓ hρ)
      rw [evalE_subst0] at hbm
      apply eMemSem_mk; dsimp only [evalE]; rw [mem_vSigma_iff]
      exact ⟨_, _, ham, hbm, rfl⟩
    | .fst _ _ hp =>
      dsimp only [derivMaxLevel] at hlev
      have hplev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev))
      have hpm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hp hplev hΓ hρ)
      dsimp only [evalE] at hpm; rw [mem_vSigma_iff] at hpm
      rcases hpm with ⟨a, b, ha, _, hpeq⟩
      apply eMemSem_mk; dsimp only [evalE]; rw [hpeq, kFst_kpair]; exact ha
    | .snd _ _ hp =>
      dsimp only [derivMaxLevel] at hlev
      have hplev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev))
      have hpm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hp hplev hΓ hρ)
      dsimp only [evalE] at hpm; rw [mem_vSigma_iff] at hpm
      rcases hpm with ⟨a, b, _, hb, hpeq⟩
      apply eMemSem_mk; dsimp only [evalE]; rw [hpeq, kSnd_kpair, evalE_subst0]
      dsimp only [evalE]; rw [hpeq, kFst_kpair]; exact hb
    | .path (u := u) _ _ _ =>
      dsimp only [derivMaxLevel] at hlev
      apply eMemSem_type (Nat.le_trans (Nat.le_max_left _ _) hlev)
      intro _; exact smallSet_ePath _ _
    | .refl _ _ =>
      apply eMemSem_mk; dsimp only [evalE]; exact mem_ePath_iff.mpr ⟨rfl, rfl⟩
    | .transport hA hP ha _ hp hu =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h1)
      have hPlev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) h1)
      have h2 := Nat.le_trans (Nat.le_max_right _ _) h1
      have halev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h2)
      have hplev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h2)
      have hulev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h2)
      have hA_ne := deriv_ne_type1 hA hAlev hΓ
      have hP_ne := deriv_ne_type1 hP hPlev (eWfCtx_cons hΓ hA_ne)
      have ha_ne := deriv_ne_type1 ha halev hΓ
      have hpm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hp hplev hΓ hρ)
      dsimp only [evalE] at hpm
      have heq := (mem_ePath_iff.mp hpm).1
      have hum := eMemSem_of_ne (subst0_eNe_type1 ha_ne hP_ne) (soundness_badModel ct hu hulev hΓ hρ)
      apply eMemSem_mk; dsimp only [evalE]
      rw [evalE_subst0] at hum ⊢; rw [← heq]; exact hum
    | .trunc (u := u) _ =>
      dsimp only [derivMaxLevel] at hlev
      apply eMemSem_type (Nat.le_trans (Nat.le_max_left _ _) hlev)
      intro _; exact smallSet_eTrunc _
    | .truncIn hA ha =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) h1
      have halev := Nat.le_trans (Nat.le_max_right _ _) h1
      have ham := eMemSem_of_ne (deriv_ne_type1 hA hAlev hΓ) (soundness_badModel ct ha halev hΓ hρ)
      apply eMemSem_mk; dsimp only [evalE]; exact mem_eTrunc_iff.mpr ⟨⟨_, ham⟩, rfl⟩
    | .truncIsProp _ =>
      apply eMemSem_mk
      dsimp only [isPropTy, evalE]
      rw [mem_vPi_iff]
      refine ⟨_, fun x hx => ?_, rfl⟩
      dsimp only [evalE]; rw [evalE_shift, mem_vPi_iff]
      refine ⟨_, fun y hy => ?_, rfl⟩
      dsimp only [evalE, envCons]
      exact mem_ePath_iff.mpr ⟨(mem_eTrunc_iff.mp hx).2.trans (mem_eTrunc_iff.mp hy).2.symm, rfl⟩
    | .truncElim (A := A) _ _ _ hf ht =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have h2 := Nat.le_trans (Nat.le_max_right _ _) h1
      have hflev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h2)
      have htlev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h2)
      have hfm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hf hflev hΓ hρ)
      have htm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct ht htlev hΓ hρ)
      dsimp only [evalE] at hfm htm
      rw [mem_vPi_iff] at hfm
      rcases hfm with ⟨g, hg, hfeq⟩
      have hex : ∃ a, V.mem a (evalE ct ρ A) := (mem_eTrunc_iff.mp htm).1
      apply eMemSem_mk; dsimp only [evalE]
      rw [dif_pos hex, hfeq, vApp_vFun (Classical.choose_spec hex)]
      have hres := hg _ (Classical.choose_spec hex)
      rw [evalE_shift] at hres; exact hres
    | .eps (ℓ := ℓ) _ =>
      dsimp only [derivMaxLevel] at hlev
      have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hlev)
      subst hℓ0
      apply eMemSem_mk; dsimp only [evalE]
      exact epsChoice_mem_epsTy0 ct ρ
    | .epsExists (ℓ := ℓ) =>
      dsimp only [derivMaxLevel] at hlev
      have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hlev)
      subst hℓ0
      apply eMemSem_mk; dsimp only [evalE]
      exact mem_eTrunc_iff.mpr ⟨epsTy0_inhabited ct ρ, rfl⟩
    | .indTy d hmem =>
      cases hmem with
      | head =>
        apply eMemSem_type (Nat.zero_le 1)
        intro _; dsimp only [evalE]
        cases ct
        · exact smallSet_empty
        · exact smallSet_unit
      | tail _ h => cases h
    | .indCtor d hmem _ =>
      cases hmem with
      | head =>
        apply eMemSem_mk
        dsimp only [badDecl, evalE]
        rw [evalE_epsBool]
        cases ct
        · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
          rw [mem_vPi_iff]
          refine ⟨fun _ => V.empty, fun x hx => ?_, rfl⟩
          exact False.elim (v0_ne_v1 (mem_ePath_iff.mp hx).1)
        · rw [if_pos rfl, if_pos rfl]
          rw [mem_vPi_iff]
          refine ⟨fun _ => v0, fun _ _ => mem_vUnitSet.mpr rfl, rfl⟩
      | tail _ h => cases h
    | .conv ht hAB =>
      dsimp only [derivMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have htlev := Nat.le_trans (Nat.le_max_left _ _) h1
      have hABlev := Nat.le_trans (Nat.le_max_right _ _) h1
      have ⟨hAne, _⟩ := conv_ne_type1 hAB hABlev hΓ
      have heq := soundness_badConv ct hAB hABlev hΓ hρ
      have htm := eMemSem_of_ne hAne (soundness_badModel ct ht htlev hΓ hρ)
      apply eMemSem_mk; rw [← heq]; exact htm

  theorem soundness_badConv (ct : Bool) {allowEps : Bool} {Γ t u A} (c : ConvE badSig allowEps Γ t u A)
      (hlev : convMaxLevel c ≤ 1) (hΓ : EWfCtx Γ) {ρ : Nat → W} (hρ : EEnvOk ct ρ Γ) :
      evalE ct ρ t = evalE ct ρ u := by
    match c with
    | .refl _ => rfl
    | .symm h => exact (soundness_badConv ct h hlev hΓ hρ).symm
    | .trans h1 h2 =>
      exact (soundness_badConv ct h1 (Nat.le_trans (Nat.le_max_left _ _) hlev) hΓ hρ).trans
            (soundness_badConv ct h2 (Nat.le_trans (Nat.le_max_right _ _) hlev) hΓ hρ)
    | .conv_ty h1 _ =>
      exact soundness_badConv ct h1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)) hΓ hρ
    | .beta_pi hA _ _ ha =>
      dsimp only [convMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h1)
      have halev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h1)
      have ham := eMemSem_of_ne (deriv_ne_type1 hA hAlev hΓ) (soundness_badModel ct ha halev hΓ hρ)
      dsimp only [evalE]; rw [vApp_vFun ham, evalE_subst0]
    | .pi_eta (f := f) _ _ hf =>
      dsimp only [convMaxLevel] at hlev
      have hflev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev))
      have hfm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hf hflev hΓ hρ)
      dsimp only [evalE, envCons] at hfm ⊢
      have hshift : (fun x => vApp (evalE ct (envCons x ρ) (shift f)) x) = vApp (evalE ct ρ f) :=
        funext fun x => by rw [evalE_shift]
      rw [hshift]; exact (vFun_vApp_eta hfm).symm
    | .beta_fst _ _ _ _ => dsimp only [evalE]; exact kFst_kpair _ _
    | .beta_snd _ _ _ _ => dsimp only [evalE]; exact kSnd_kpair _ _
    | .sigma_eta _ _ hp =>
      dsimp only [convMaxLevel] at hlev
      have hplev := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev))
      have hpm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel ct hp hplev hΓ hρ)
      dsimp only [evalE] at hpm ⊢; rw [mem_vSigma_iff] at hpm
      rcases hpm with ⟨a, b, _, _, hpeq⟩
      rw [hpeq, kFst_kpair, kSnd_kpair]
    | .beta_transport _ _ _ _ => rfl
    | .cong_pi (A := A) hA hB =>
      dsimp only [convMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) h1
      have hBlev := Nat.le_trans (Nat.le_max_right _ _) h1
      have hAeq := soundness_badConv ct hA hAlev hΓ hρ
      have hA_ne := (conv_ne_type1 hA hAlev hΓ).1
      dsimp only [evalE]; rw [hAeq]
      apply vPi_ext; intro x hx
      exact soundness_badConv ct hB hBlev (eWfCtx_cons hΓ hA_ne) (eEnvOk_cons hρ (hAeq.symm ▸ hx))
    | .cong_sigma (A := A) hA hB =>
      dsimp only [convMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) hlev
      have hAlev := Nat.le_trans (Nat.le_max_left _ _) h1
      have hBlev := Nat.le_trans (Nat.le_max_right _ _) h1
      have hAeq := soundness_badConv ct hA hAlev hΓ hρ
      have hA_ne := (conv_ne_type1 hA hAlev hΓ).1
      dsimp only [evalE]; rw [hAeq]
      apply vSigma_ext; intro x hx
      exact soundness_badConv ct hB hBlev (eWfCtx_cons hΓ hA_ne) (eEnvOk_cons hρ (hAeq.symm ▸ hx))
    | .cong_ElU hA =>
      exact soundness_badConv ct hA (Nat.le_trans (Nat.le_max_right _ _) hlev) hΓ hρ
    | .cong_path _ ha hb =>
      dsimp only [convMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)
      have halev := Nat.le_trans (Nat.le_max_left _ _) h1
      have hblev := Nat.le_trans (Nat.le_max_right _ _) h1
      dsimp only [evalE]
      rw [soundness_badConv ct ha halev hΓ hρ, soundness_badConv ct hb hblev hΓ hρ]
    | .cong_trunc hA =>
      dsimp only [evalE]
      rw [soundness_badConv ct hA (Nat.le_trans (Nat.le_max_right _ _) hlev) hΓ hρ]
    | .cong_app _ _ hf ha =>
      dsimp only [convMaxLevel] at hlev
      have h1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hlev)
      have hflev := Nat.le_trans (Nat.le_max_left _ _) h1
      have halev := Nat.le_trans (Nat.le_max_right _ _) h1
      dsimp only [evalE]
      rw [soundness_badConv ct hf hflev hΓ hρ, soundness_badConv ct ha halev hΓ hρ]
end

/-- In `ℳ_true` (`epsBool = btrue`), `badProp := ∥ Bad ∥₁` is inhabited! -/
theorem badProp_holds_in_M_true (ρ : Nat → W) :
    V.mem v0 (evalE true ρ badProp) := by
  dsimp only [badProp, evalE]
  exact mem_eTrunc_iff.mpr ⟨⟨v0, mem_vUnitSet.mpr rfl⟩, rfl⟩

/-- In `ℳ_false` (`epsBool = bfalse`), `badProp := ∥ Bad ∥₁` is strictly empty! -/
theorem badProp_empty_in_M_false (ρ : Nat → W) :
    ∀ x, ¬ V.mem x (evalE false ρ badProp) := by
  intro x hx
  dsimp only [badProp, evalE] at hx
  rcases (mem_eTrunc_iff.mp hx).1 with ⟨a, ha⟩
  exact IterSet.V.not_mem_empty a ha

/-- Because `ℳ_false` models `Deriv badSig allowEps` (for BOTH `allowEps = true` and `false`,
    at level `≤ 1`), `badProp` is NOT provable at level `≤ 1`! -/
theorem badProp_not_provable {allowEps : Bool} :
    ∀ (t' : ETerm) (d : Deriv badSig allowEps [] t' badProp), derivMaxLevel d ≤ 1 → False := by
  intro t' d hlev
  have hΓ : EWfCtx [] := fun _ _ h => by cases h
  have hρ : EEnvOk false (fun _ => V.empty) [] := fun _ _ h => by cases h
  have hm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel false d hlev hΓ hρ)
  exact badProp_empty_in_M_false (fun _ => V.empty) _ hm

/-- Because `ℳ_true` models `Deriv badSig true` (at level `≤ 1`) and validates `badProp`,
    `¬ badProp := pi badProp (El bfalse)` is NOT provable at level `≤ 1` either! -/
theorem badProp_not_refutable {allowEps : Bool} :
    ∀ (t' : ETerm) (d : Deriv badSig allowEps [] t' (.pi badProp (.El .bfalse))),
      derivMaxLevel d ≤ 1 → False := by
  intro t' d hlev
  have hΓ : EWfCtx [] := fun _ _ h => by cases h
  have hρ : EEnvOk true (fun _ => V.empty) [] := fun _ _ h => by cases h
  have hm := eMemSem_of_ne (by intro hc; cases hc) (soundness_badModel true d hlev hΓ hρ)
  dsimp only [evalE] at hm
  rw [mem_vPi_iff] at hm
  rcases hm with ⟨g, hg, _⟩
  have hBot := hg v0 (badProp_holds_in_M_true (fun _ => V.empty))
  have ⟨h01, _⟩ := ePrfSet_eq_iff.mp hBot
  exact v0_ne_v1 h01

end BadModel

/-- **Theorem 4b (Sharpness of the Parameterless-Inductive Side Condition):**
    For `data Bad : Type 0 where mk : Path Bool epsBool btrue → Bad` (`badDecl`) and the
    `eps`-free closed hProp `badProp := ∥ Bad ∥₁`:
    1. `badProp` is `eps`-free, well-typed, and provably an hProp without `eps`,
    2. under `epsBool = btrue`, `badProp` is provable with `eps` (`badProof`, level `≤ 1`),
    3. `badProp` is genuinely **choice-dependent** across sound `V.{1}` models of
       `Deriv badSig true` (at level `≤ 1`): `ℳ_true` (`epsBool = btrue`) validates `badProp`,
       while `ℳ_false` (`epsBool = bfalse`) refutes `badProp` — so `badProp` is independent
       (neither provable nor refutable at level `≤ 1`), and
    4. without `eps`, `badDecl`'s constructor is untypable at any universe level and `badProp`
       is unprovable at level `≤ 1`. -/
theorem eps_elim_sharp :
    epsFree badProp ∧
    Nonempty (WfSig badSig true) ∧
    Nonempty (Deriv badSig false [] badProp (.type 0)) ∧
    Nonempty (Deriv badSig false [] (.truncIsProp (.indTy 0)) (isPropTy badProp)) ∧
    (∃ t, ∃ d : Deriv badSig true [badCond] t badProp, derivMaxLevel d ≤ 1) ∧
    (IterSet.V.mem NonConservativity.v0 (evalE true (fun _ => IterSet.V.empty) badProp) ∧
     ∀ x, ¬ IterSet.V.mem x (evalE false (fun _ => IterSet.V.empty) badProp)) ∧
    (∀ Γ A, ¬ Nonempty (Deriv badSig false Γ (.indCtor 0) A)) ∧
    (∀ {allowEps : Bool} (t' : ETerm) (d : Deriv badSig allowEps [] t' badProp),
      derivMaxLevel d ≤ 1 → False) ∧
    (∀ {allowEps : Bool} (t' : ETerm) (d : Deriv badSig allowEps [] t' (.pi badProp (.El .bfalse))),
      derivMaxLevel d ≤ 1 → False) :=
  ⟨badProp_epsFree,
   ⟨badSig_wf_true⟩,
   ⟨badProp_typed_false⟩,
   ⟨badProp_isProp_false⟩,
   ⟨badProofTerm, badProof, badProof_maxLevel_le_one⟩,
   ⟨badProp_holds_in_M_true _, badProp_empty_in_M_false _⟩,
   fun _ _ => badCtor_untypable_without_eps,
   fun t' d h => badProp_not_provable t' d h,
   fun t' d h => badProp_not_refutable t' d h⟩

end EpsElim
end CicCubical
