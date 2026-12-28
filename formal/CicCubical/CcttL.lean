/-!
# Target Core Calculus `CcttL` (Stratum L: Pure Dependent Logic in CCTT)

De Bruijn formalization of the Stratum L fragment of Cartesian Cubical Type Theory:
- Predicative universes `Type ℓ : Type (ℓ + 1)`
- Boolean proposition classifier `omega` (`Ω : Type 0`, with `otrue`, `ofalse`, `omegaRec`)
- Empty type `empty` (`⊥ : Type 0`) with `emptyRec` and judgmental `empty_eta` (`η_⊥`)
- Algebraic data types `unit`, `bool`, `nat` with dependent eliminators
- Dependent products `pi` with β and `pi_eta`
- Dependent pairs `sigma` with β and `sigma_eta`
- 1-field records `rec1` with β and `rec1_eta`
- Path types `path A a b` with `refl`, `transport` (coe), and `hsetUip` on Stratum L hSets

Key derived definitions and theorems (NOT baked in as primitives):
- `El p := rec1 (pi (path omega p ofalse) empty)`
- `el_proof_irrel`: **proved** inside `CcttL` solely from `rec1_eta`, `pi_eta`,
  `empty_eta`, and congruence rules!
- `elTrue : El otrue`: **constructed** inside `CcttL` using `omegaRec` and `transport`!
- `elFalseElim : El ofalse → C`: **constructed** using `proj1`, `refl`, and `emptyRec`!
- `pathSym`, `pathTrans` (hcom on paths): **constructed** from `transport` and `refl`!

Zero external dependencies; purely constructive (zero axioms).
-/

namespace CicCubical
namespace CcttL

/-- De Bruijn terms of Stratum L Cartesian Cubical Type Theory. -/
inductive Term : Type
  | var (x : Nat)
  | type (u : Nat)
  | omega
  | otrue
  | ofalse
  | omegaRec (C t f p : Term)
  | empty
  | emptyRec (C e : Term)
  | unit
  | unitTT
  | unitRec (C u x : Term)
  | bool
  | btrue
  | bfalse
  | boolRec (C t f b : Term)
  | nat
  | nzero
  | nsucc (n : Term)
  | natRec (C z s n : Term)
  | pi (A B : Term)
  | lam (A b : Term)
  | app (f a : Term)
  | sigma (A B : Term)
  | pair (a b : Term)
  | fst (p : Term)
  | snd (p : Term)
  | rec1 (A : Term)
  | mkRec1 (a : Term)
  | proj1 (r : Term)
  | path (A a b : Term)
  | refl (A a : Term)
  | transport (A P a b q u : Term)
  | hsetUip (A a b p q : Term)
  deriving DecidableEq, Repr

abbrev Ctx := List Term

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : Term → Term
  | .var x => .var (ρ x)
  | .type u => .type u
  | .omega => .omega
  | .otrue => .otrue
  | .ofalse => .ofalse
  | .omegaRec C t f p => .omegaRec (ren (liftRen ρ) C) (ren ρ t) (ren ρ f) (ren ρ p)
  | .empty => .empty
  | .emptyRec C e => .emptyRec (ren ρ C) (ren ρ e)
  | .unit => .unit
  | .unitTT => .unitTT
  | .unitRec C u x => .unitRec (ren (liftRen ρ) C) (ren ρ u) (ren ρ x)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec C t f b => .boolRec (ren (liftRen ρ) C) (ren ρ t) (ren ρ f) (ren ρ b)
  | .nat => .nat
  | .nzero => .nzero
  | .nsucc n => .nsucc (ren ρ n)
  | .natRec C z s n => .natRec (ren (liftRen ρ) C) (ren ρ z) (ren ρ s) (ren ρ n)
  | .pi A B => .pi (ren ρ A) (ren (liftRen ρ) B)
  | .lam A b => .lam (ren ρ A) (ren (liftRen ρ) b)
  | .app f a => .app (ren ρ f) (ren ρ a)
  | .sigma A B => .sigma (ren ρ A) (ren (liftRen ρ) B)
  | .pair a b => .pair (ren ρ a) (ren ρ b)
  | .fst p => .fst (ren ρ p)
  | .snd p => .snd (ren ρ p)
  | .rec1 A => .rec1 (ren ρ A)
  | .mkRec1 a => .mkRec1 (ren ρ a)
  | .proj1 r => .proj1 (ren ρ r)
  | .path A a b => .path (ren ρ A) (ren ρ a) (ren ρ b)
  | .refl A a => .refl (ren ρ A) (ren ρ a)
  | .transport A P a b q u =>
      .transport (ren ρ A) (ren (liftRen ρ) P) (ren ρ a) (ren ρ b) (ren ρ q) (ren ρ u)
  | .hsetUip A a b p q => .hsetUip (ren ρ A) (ren ρ a) (ren ρ b) (ren ρ p) (ren ρ q)

def shift (t : Term) : Term := ren (· + 1) t

def liftSub (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift (σ n)

def subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .type u => .type u
  | .omega => .omega
  | .otrue => .otrue
  | .ofalse => .ofalse
  | .omegaRec C t f p => .omegaRec (subst (liftSub σ) C) (subst σ t) (subst σ f) (subst σ p)
  | .empty => .empty
  | .emptyRec C e => .emptyRec (subst σ C) (subst σ e)
  | .unit => .unit
  | .unitTT => .unitTT
  | .unitRec C u x => .unitRec (subst (liftSub σ) C) (subst σ u) (subst σ x)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec C t f b => .boolRec (subst (liftSub σ) C) (subst σ t) (subst σ f) (subst σ b)
  | .nat => .nat
  | .nzero => .nzero
  | .nsucc n => .nsucc (subst σ n)
  | .natRec C z s n => .natRec (subst (liftSub σ) C) (subst σ z) (subst σ s) (subst σ n)
  | .pi A B => .pi (subst σ A) (subst (liftSub σ) B)
  | .lam A b => .lam (subst σ A) (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)
  | .sigma A B => .sigma (subst σ A) (subst (liftSub σ) B)
  | .pair a b => .pair (subst σ a) (subst σ b)
  | .fst p => .fst (subst σ p)
  | .snd p => .snd (subst σ p)
  | .rec1 A => .rec1 (subst σ A)
  | .mkRec1 a => .mkRec1 (subst σ a)
  | .proj1 r => .proj1 (subst σ r)
  | .path A a b => .path (subst σ A) (subst σ a) (subst σ b)
  | .refl A a => .refl (subst σ A) (subst σ a)
  | .transport A P a b q u =>
      .transport (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ b) (subst σ q) (subst σ u)
  | .hsetUip A a b p q => .hsetUip (subst σ A) (subst σ a) (subst σ b) (subst σ p) (subst σ q)

def sub0 (a : Term) : Nat → Term
  | 0 => a
  | n + 1 => .var n

def subst0 (a b : Term) : Term := subst (sub0 a) b

def natStepSub : Nat → Term
  | 0 => .nsucc (.var 1)
  | n + 1 => .var (n + 2)

def natStepTarget (C : Term) : Term := subst natStepSub C

/-! ### Renaming and Substitution Algebra (pointwise, zero axioms) -/

theorem liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ x, liftRen ρ₁ x = liftRen ρ₂ x
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (h n)

theorem ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t, ren ρ₁ t = ren ρ₂ t := by
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var x => exact congrArg Term.var (h x)
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ihC (liftRen_ext h), iht h, ihf h, ihp h]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [ren]; rw [ihC h, ihe h]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx => dsimp only [ren]; rw [ihC (liftRen_ext h), ihu h, ihx h]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [ren]; rw [ihC (liftRen_ext h), iht h, ihf h, ihb h]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [ren]; rw [ihn h]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [ren]; rw [ihC (liftRen_ext h), ihz h, ihs h, ihn h]
  | pi A B ihA ihB => dsimp only [ren]; rw [ihA h, ihB (liftRen_ext h)]
  | lam A b ihA ihb => dsimp only [ren]; rw [ihA h, ihb (liftRen_ext h)]
  | app f a ihf iha => dsimp only [ren]; rw [ihf h, iha h]
  | sigma A B ihA ihB => dsimp only [ren]; rw [ihA h, ihB (liftRen_ext h)]
  | pair a b iha ihb => dsimp only [ren]; rw [iha h, ihb h]
  | fst p ihp => dsimp only [ren]; rw [ihp h]
  | snd p ihp => dsimp only [ren]; rw [ihp h]
  | rec1 A ihA => dsimp only [ren]; rw [ihA h]
  | mkRec1 a iha => dsimp only [ren]; rw [iha h]
  | proj1 r ihr => dsimp only [ren]; rw [ihr h]
  | path A a b ihA iha ihb => dsimp only [ren]; rw [ihA h, iha h, ihb h]
  | refl A a ihA iha => dsimp only [ren]; rw [ihA h, iha h]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren]; rw [ihA h, ihP (liftRen_ext h), iha h, ihb h, ihq h, ihu h]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [ren]; rw [ihA h, iha h, ihb h, ihp h, ihq h]

theorem liftRen_id : ∀ x, liftRen id x = id x
  | 0 => rfl
  | _ + 1 => rfl

theorem ren_id : ∀ t, ren id t = t := by
  intro t
  induction t with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ren_ext liftRen_id, ihC, iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [ren]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx => dsimp only [ren]; rw [ren_ext liftRen_id, ihC, ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [ren]; rw [ren_ext liftRen_id, ihC, iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [ren]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [ren]; rw [ren_ext liftRen_id, ihC, ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [ren]; rw [ihA, ren_ext liftRen_id, ihB]
  | lam A b ihA ihb => dsimp only [ren]; rw [ihA, ren_ext liftRen_id, ihb]
  | app f a ihf iha => dsimp only [ren]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [ren]; rw [ihA, ren_ext liftRen_id, ihB]
  | pair a b iha ihb => dsimp only [ren]; rw [iha, ihb]
  | fst p ihp => dsimp only [ren]; rw [ihp]
  | snd p ihp => dsimp only [ren]; rw [ihp]
  | rec1 A ihA => dsimp only [ren]; rw [ihA]
  | mkRec1 a iha => dsimp only [ren]; rw [iha]
  | proj1 r ihr => dsimp only [ren]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [ren]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren]; rw [ihA, ren_ext liftRen_id, ihP, iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [ren]; rw [ihA, iha, ihb, ihp, ihq]

theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ x, liftRen ρ₁ (liftRen ρ₂ x) = liftRen (fun n => ρ₁ (ρ₂ n)) x
  | 0 => rfl
  | _ + 1 => rfl

theorem ren_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ t, ren ρ₁ (ren ρ₂ t) = ren (fun x => ρ₁ (ρ₂ x)) t := by
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ihC, ren_ext (liftRen_comp ρ₁ ρ₂), iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [ren]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [ren]; rw [ihC, ren_ext (liftRen_comp ρ₁ ρ₂), ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [ren]; rw [ihC, ren_ext (liftRen_comp ρ₁ ρ₂), iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [ren]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [ren]; rw [ihC, ren_ext (liftRen_comp ρ₁ ρ₂), ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [ren]; rw [ihA, ihB, ren_ext (liftRen_comp ρ₁ ρ₂)]
  | lam A b ihA ihb => dsimp only [ren]; rw [ihA, ihb, ren_ext (liftRen_comp ρ₁ ρ₂)]
  | app f a ihf iha => dsimp only [ren]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [ren]; rw [ihA, ihB, ren_ext (liftRen_comp ρ₁ ρ₂)]
  | pair a b iha ihb => dsimp only [ren]; rw [iha, ihb]
  | fst p ihp => dsimp only [ren]; rw [ihp]
  | snd p ihp => dsimp only [ren]; rw [ihp]
  | rec1 A ihA => dsimp only [ren]; rw [ihA]
  | mkRec1 a iha => dsimp only [ren]; rw [iha]
  | proj1 r ihr => dsimp only [ren]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [ren]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren]; rw [ihA, ihP, ren_ext (liftRen_comp ρ₁ ρ₂), iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [ren]; rw [ihA, iha, ihb, ihp, ihq]

theorem liftSub_ext {σ₁ σ₂ : Nat → Term} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, liftSub σ₁ x = liftSub σ₂ x
  | 0 => rfl
  | n + 1 => congrArg shift (h n)

theorem subst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t, subst σ₁ t = subst σ₂ t := by
  intro t
  induction t generalizing σ₁ σ₂ with
  | var x => exact h x
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [ihC (liftSub_ext h), iht h, ihf h, ihp h]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [subst]; rw [ihC h, ihe h]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx => dsimp only [subst]; rw [ihC (liftSub_ext h), ihu h, ihx h]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [subst]; rw [ihC (liftSub_ext h), iht h, ihf h, ihb h]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [subst]; rw [ihn h]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [subst]; rw [ihC (liftSub_ext h), ihz h, ihs h, ihn h]
  | pi A B ihA ihB => dsimp only [subst]; rw [ihA h, ihB (liftSub_ext h)]
  | lam A b ihA ihb => dsimp only [subst]; rw [ihA h, ihb (liftSub_ext h)]
  | app f a ihf iha => dsimp only [subst]; rw [ihf h, iha h]
  | sigma A B ihA ihB => dsimp only [subst]; rw [ihA h, ihB (liftSub_ext h)]
  | pair a b iha ihb => dsimp only [subst]; rw [iha h, ihb h]
  | fst p ihp => dsimp only [subst]; rw [ihp h]
  | snd p ihp => dsimp only [subst]; rw [ihp h]
  | rec1 A ihA => dsimp only [subst]; rw [ihA h]
  | mkRec1 a iha => dsimp only [subst]; rw [iha h]
  | proj1 r ihr => dsimp only [subst]; rw [ihr h]
  | path A a b ihA iha ihb => dsimp only [subst]; rw [ihA h, iha h, ihb h]
  | refl A a ihA iha => dsimp only [subst]; rw [ihA h, iha h]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst]; rw [ihA h, ihP (liftSub_ext h), iha h, ihb h, ihq h, ihu h]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [subst]; rw [ihA h, iha h, ihb h, ihp h, ihq h]

theorem liftSub_var : ∀ x, liftSub Term.var x = .var x
  | 0 => rfl
  | _ + 1 => rfl

theorem subst_id : ∀ t, subst Term.var t = t := by
  intro t
  induction t with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [subst_ext liftSub_var, ihC, iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [subst]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx => dsimp only [subst]; rw [subst_ext liftSub_var, ihC, ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [subst]; rw [subst_ext liftSub_var, ihC, iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [subst]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [subst]; rw [subst_ext liftSub_var, ihC, ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [subst]; rw [ihA, subst_ext liftSub_var, ihB]
  | lam A b ihA ihb => dsimp only [subst]; rw [ihA, subst_ext liftSub_var, ihb]
  | app f a ihf iha => dsimp only [subst]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [subst]; rw [ihA, subst_ext liftSub_var, ihB]
  | pair a b iha ihb => dsimp only [subst]; rw [iha, ihb]
  | fst p ihp => dsimp only [subst]; rw [ihp]
  | snd p ihp => dsimp only [subst]; rw [ihp]
  | rec1 A ihA => dsimp only [subst]; rw [ihA]
  | mkRec1 a iha => dsimp only [subst]; rw [iha]
  | proj1 r ihr => dsimp only [subst]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [subst]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst]; rw [ihA, subst_ext liftSub_var, ihP, iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [subst]; rw [ihA, iha, ihb, ihp, ihq]

theorem liftSub_ren (ρ : Nat → Nat) (σ : Nat → Term) :
    ∀ x, ren (liftRen ρ) (liftSub σ x) = liftSub (fun n => ren ρ (σ n)) x
  | 0 => rfl
  | n + 1 => by
    dsimp only [liftSub, shift]; rw [ren_comp, ren_comp]
    exact ren_ext (fun _ => rfl) (σ n)

theorem ren_subst (ρ : Nat → Nat) (σ : Nat → Term) :
    ∀ t, ren ρ (subst σ t) = subst (fun x => ren ρ (σ x)) t := by
  intro t
  induction t generalizing ρ σ with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [subst, ren]; rw [ihC, subst_ext (liftSub_ren ρ σ), iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [subst, ren]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [subst, ren]; rw [ihC, subst_ext (liftSub_ren ρ σ), ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [subst, ren]; rw [ihC, subst_ext (liftSub_ren ρ σ), iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [subst, ren]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [subst, ren]; rw [ihC, subst_ext (liftSub_ren ρ σ), ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [subst, ren]; rw [ihA, ihB, subst_ext (liftSub_ren ρ σ)]
  | lam A b ihA ihb => dsimp only [subst, ren]; rw [ihA, ihb, subst_ext (liftSub_ren ρ σ)]
  | app f a ihf iha => dsimp only [subst, ren]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [subst, ren]; rw [ihA, ihB, subst_ext (liftSub_ren ρ σ)]
  | pair a b iha ihb => dsimp only [subst, ren]; rw [iha, ihb]
  | fst p ihp => dsimp only [subst, ren]; rw [ihp]
  | snd p ihp => dsimp only [subst, ren]; rw [ihp]
  | rec1 A ihA => dsimp only [subst, ren]; rw [ihA]
  | mkRec1 a iha => dsimp only [subst, ren]; rw [iha]
  | proj1 r ihr => dsimp only [subst, ren]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [subst, ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [subst, ren]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst, ren]; rw [ihA, ihP, subst_ext (liftSub_ren ρ σ), iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [subst, ren]; rw [ihA, iha, ihb, ihp, ihq]

theorem liftSub_comp_ren (σ : Nat → Term) (ρ : Nat → Nat) :
    ∀ x, liftSub σ (liftRen ρ x) = liftSub (fun n => σ (ρ n)) x
  | 0 => rfl
  | _ + 1 => rfl

theorem subst_ren (σ : Nat → Term) (ρ : Nat → Nat) :
    ∀ t, subst σ (ren ρ t) = subst (fun x => σ (ρ x)) t := by
  intro t
  induction t generalizing σ ρ with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_comp_ren σ ρ), iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [ren, subst]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_comp_ren σ ρ), ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_comp_ren σ ρ), iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [ren, subst]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_comp_ren σ ρ), ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [ren, subst]; rw [ihA, ihB, subst_ext (liftSub_comp_ren σ ρ)]
  | lam A b ihA ihb => dsimp only [ren, subst]; rw [ihA, ihb, subst_ext (liftSub_comp_ren σ ρ)]
  | app f a ihf iha => dsimp only [ren, subst]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [ren, subst]; rw [ihA, ihB, subst_ext (liftSub_comp_ren σ ρ)]
  | pair a b iha ihb => dsimp only [ren, subst]; rw [iha, ihb]
  | fst p ihp => dsimp only [ren, subst]; rw [ihp]
  | snd p ihp => dsimp only [ren, subst]; rw [ihp]
  | rec1 A ihA => dsimp only [ren, subst]; rw [ihA]
  | mkRec1 a iha => dsimp only [ren, subst]; rw [iha]
  | proj1 r ihr => dsimp only [ren, subst]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [ren, subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [ren, subst]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren, subst]; rw [ihA, ihP, subst_ext (liftSub_comp_ren σ ρ), iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [ren, subst]; rw [ihA, iha, ihb, ihp, ihq]

theorem liftSub_comp (σ₁ σ₂ : Nat → Term) :
    ∀ x, subst (liftSub σ₁) (liftSub σ₂ x) = liftSub (fun n => subst σ₁ (σ₂ n)) x
  | 0 => rfl
  | n + 1 => by
    dsimp only [liftSub, shift]; rw [subst_ren, ren_subst]
    exact subst_ext (fun _ => rfl) (σ₂ n)

theorem subst_comp (σ₁ σ₂ : Nat → Term) :
    ∀ t, subst σ₁ (subst σ₂ t) = subst (fun x => subst σ₁ (σ₂ x)) t := by
  intro t
  induction t generalizing σ₁ σ₂ with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [ihC, subst_ext (liftSub_comp σ₁ σ₂), iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [subst]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [subst]; rw [ihC, subst_ext (liftSub_comp σ₁ σ₂), ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [subst]; rw [ihC, subst_ext (liftSub_comp σ₁ σ₂), iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [subst]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [subst]; rw [ihC, subst_ext (liftSub_comp σ₁ σ₂), ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [subst]; rw [ihA, ihB, subst_ext (liftSub_comp σ₁ σ₂)]
  | lam A b ihA ihb => dsimp only [subst]; rw [ihA, ihb, subst_ext (liftSub_comp σ₁ σ₂)]
  | app f a ihf iha => dsimp only [subst]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [subst]; rw [ihA, ihB, subst_ext (liftSub_comp σ₁ σ₂)]
  | pair a b iha ihb => dsimp only [subst]; rw [iha, ihb]
  | fst p ihp => dsimp only [subst]; rw [ihp]
  | snd p ihp => dsimp only [subst]; rw [ihp]
  | rec1 A ihA => dsimp only [subst]; rw [ihA]
  | mkRec1 a iha => dsimp only [subst]; rw [iha]
  | proj1 r ihr => dsimp only [subst]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [subst]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst]; rw [ihA, ihP, subst_ext (liftSub_comp σ₁ σ₂), iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [subst]; rw [ihA, iha, ihb, ihp, ihq]

theorem subst0_ren (ρ : Nat → Nat) (a b : Term) :
    ren ρ (subst0 a b) = subst0 (ren ρ a) (ren (liftRen ρ) b) := by
  dsimp only [subst0]; rw [ren_subst, subst_ren]
  apply subst_ext
  intro x
  cases x with
  | zero => rfl
  | succ n => rfl

theorem subst0_subst (σ : Nat → Term) (a b : Term) :
    subst σ (subst0 a b) = subst0 (subst σ a) (subst (liftSub σ) b) := by
  dsimp only [subst0]; rw [subst_comp, subst_comp]
  apply subst_ext
  intro x
  cases x with
  | zero => rfl
  | succ n =>
    dsimp only [sub0, liftSub, shift]; rw [subst_ren]
    exact (subst_id (σ n)).symm

theorem subst0_shift (a b : Term) : subst0 a (shift b) = b := by
  dsimp only [subst0, shift]; rw [subst_ren]
  exact subst_id b

theorem ren_natStepTarget (ρ : Nat → Nat) (C : Term) :
    ren (liftRen (liftRen ρ)) (natStepTarget C) = natStepTarget (ren (liftRen ρ) C) := by
  dsimp only [natStepTarget]; rw [ren_subst, subst_ren]
  apply subst_ext
  intro x
  cases x with
  | zero => rfl
  | succ n => rfl

theorem subst_natStepTarget (σ : Nat → Term) (C : Term) :
    subst (liftSub (liftSub σ)) (natStepTarget C) = natStepTarget (subst (liftSub σ) C) := by
  dsimp only [natStepTarget]; rw [subst_comp, subst_comp]
  apply subst_ext
  intro x
  cases x with
  | zero => rfl
  | succ n =>
    dsimp only [natStepSub, subst, liftSub, shift]; rw [ren_comp, subst_ren]; dsimp only [natStepSub]
    have h1 : subst (fun y => Term.var (y + 2)) (σ n) = ren (fun y => y + 2) (σ n) := by
      have h := subst_ren Term.var (fun y => y + 2) (σ n)
      rw [subst_id] at h
      exact h.symm
    rw [h1]

/-! ### Context Lookup -/

def lookup : Ctx → Nat → Option Term
  | [], _ => none
  | A :: _, 0 => some (shift A)
  | _ :: Γ, n + 1 => (lookup Γ n).map shift

def RenOk (ρ : Nat → Nat) (Γ Δ : Ctx) : Prop :=
  ∀ x A, lookup Γ x = some A → lookup Δ (ρ x) = some (ren ρ A)

theorem renOk_lift {ρ : Nat → Nat} {Γ Δ : Ctx} (h : RenOk ρ Γ Δ) (A : Term) :
    RenOk (liftRen ρ) (A :: Γ) (ren ρ A :: Δ) := by
  intro x T hx
  cases x with
  | zero =>
    dsimp only [lookup, liftRen] at hx ⊢
    injection hx with hx
    subst hx
    apply congrArg some
    dsimp only [shift]
    rw [ren_comp, ren_comp]
    exact ren_ext (fun _ => rfl) A
  | succ n =>
    dsimp only [lookup, liftRen] at hx ⊢
    cases hln : lookup Γ n with
    | none => rw [hln] at hx; cases hx
    | some B =>
      rw [hln] at hx
      dsimp only [Option.map] at hx
      injection hx with hx
      subst hx
      rw [h n B hln]
      dsimp only [Option.map]
      apply congrArg some
      dsimp only [shift]
      rw [ren_comp, ren_comp]
      exact ren_ext (fun _ => rfl) B

theorem renOk_shift (Γ : Ctx) (A : Term) : RenOk (· + 1) Γ (A :: Γ) := by
  intro x T hx
  dsimp only [lookup]
  rw [hx]
  rfl

/-! ### Typing (`HasTypeC`) and Typed Conversion (`ConvC`) -/

/-- Syntactic Stratum-L hSet predicate for `CcttL`: holds for algebraic/decidable types,
    strict propositions `Ω` and `El p` (via `rec1 (pi empty)`), path types of hSets, and
    closure under `Π`, `Σ`, `rec1` — explicitly **excluding** universes `.type u`! -/
inductive IsHSetL : Term → Prop where
  | omega : IsHSetL .omega
  | empty : IsHSetL .empty
  | unit  : IsHSetL .unit
  | bool  : IsHSetL .bool
  | nat   : IsHSetL .nat
  | pi {A B} : IsHSetL B → IsHSetL (.pi A B)
  | sigma {A B} : IsHSetL A → IsHSetL B → IsHSetL (.sigma A B)
  | rec1 {A} : IsHSetL A → IsHSetL (.rec1 A)
  | path {A a b} : IsHSetL A → IsHSetL (.path A a b)

theorem IsHSetL.ren {ρ : Nat → Nat} {A : Term} (h : IsHSetL A) : IsHSetL (CcttL.ren ρ A) := by
  induction h generalizing ρ with
  | omega => exact .omega
  | empty => exact .empty
  | unit => exact .unit
  | bool => exact .bool
  | nat => exact .nat
  | pi _ ihB => exact .pi (ihB (ρ := liftRen ρ))
  | sigma _ _ ihA ihB => exact .sigma (ihA (ρ := ρ)) (ihB (ρ := liftRen ρ))
  | rec1 _ ihA => exact .rec1 (ihA (ρ := ρ))
  | path _ ihA => exact .path (ihA (ρ := ρ))

mutual
  inductive HasTypeC : Ctx → Term → Term → Prop
    | var {Δ x A} :
        lookup Δ x = some A →
        HasTypeC Δ (.var x) A
    | type {Δ u} :
        HasTypeC Δ (.type u) (.type (u + 1))
    | omega {Δ} :
        HasTypeC Δ .omega (.type 0)
    | otrue {Δ} :
        HasTypeC Δ .otrue .omega
    | ofalse {Δ} :
        HasTypeC Δ .ofalse .omega
    | omegaRec {Δ C t f p v} :
        HasTypeC (.omega :: Δ) C (.type v) →
        HasTypeC Δ t (subst0 .otrue C) →
        HasTypeC Δ f (subst0 .ofalse C) →
        HasTypeC Δ p .omega →
        HasTypeC Δ (.omegaRec C t f p) (subst0 p C)
    | empty {Δ} :
        HasTypeC Δ .empty (.type 0)
    | emptyRec {Δ C e u} :
        HasTypeC Δ C (.type u) →
        HasTypeC Δ e .empty →
        HasTypeC Δ (.emptyRec C e) C
    | unit {Δ} :
        HasTypeC Δ .unit (.type 0)
    | unitTT {Δ} :
        HasTypeC Δ .unitTT .unit
    | unitRec {Δ C u x v} :
        HasTypeC (.unit :: Δ) C (.type v) →
        HasTypeC Δ u (subst0 .unitTT C) →
        HasTypeC Δ x .unit →
        HasTypeC Δ (.unitRec C u x) (subst0 x C)
    | bool {Δ} :
        HasTypeC Δ .bool (.type 0)
    | btrue {Δ} :
        HasTypeC Δ .btrue .bool
    | bfalse {Δ} :
        HasTypeC Δ .bfalse .bool
    | boolRec {Δ C t f b v} :
        HasTypeC (.bool :: Δ) C (.type v) →
        HasTypeC Δ t (subst0 .btrue C) →
        HasTypeC Δ f (subst0 .bfalse C) →
        HasTypeC Δ b .bool →
        HasTypeC Δ (.boolRec C t f b) (subst0 b C)
    | nat {Δ} :
        HasTypeC Δ .nat (.type 0)
    | nzero {Δ} :
        HasTypeC Δ .nzero .nat
    | nsucc {Δ n} :
        HasTypeC Δ n .nat →
        HasTypeC Δ (.nsucc n) .nat
    | natRec {Δ C z s n v} :
        HasTypeC (.nat :: Δ) C (.type v) →
        HasTypeC Δ z (subst0 .nzero C) →
        HasTypeC Δ s (.pi .nat (.pi C (natStepTarget C))) →
        HasTypeC Δ n .nat →
        HasTypeC Δ (.natRec C z s n) (subst0 n C)
    | pi {Δ A B u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) B (.type v) →
        HasTypeC Δ (.pi A B) (.type (max u v))
    | lam {Δ A b B u} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) b B →
        HasTypeC Δ (.lam A b) (.pi A B)
    | app {Δ f a A B} :
        HasTypeC Δ f (.pi A B) →
        HasTypeC Δ a A →
        HasTypeC Δ (.app f a) (subst0 a B)
    | sigma {Δ A B u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) B (.type v) →
        HasTypeC Δ (.sigma A B) (.type (max u v))
    | pair {Δ A B a b u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) B (.type v) →
        HasTypeC Δ a A →
        HasTypeC Δ b (subst0 a B) →
        HasTypeC Δ (.pair a b) (.sigma A B)
    | fst {Δ p A B} :
        HasTypeC Δ p (.sigma A B) →
        HasTypeC Δ (.fst p) A
    | snd {Δ p A B} :
        HasTypeC Δ p (.sigma A B) →
        HasTypeC Δ (.snd p) (subst0 (.fst p) B)
    | rec1 {Δ A u} :
        HasTypeC Δ A (.type u) →
        HasTypeC Δ (.rec1 A) (.type u)
    | mkRec1 {Δ a A} :
        HasTypeC Δ a A →
        HasTypeC Δ (.mkRec1 a) (.rec1 A)
    | proj1 {Δ r A} :
        HasTypeC Δ r (.rec1 A) →
        HasTypeC Δ (.proj1 r) A
    | path {Δ A a b u} :
        HasTypeC Δ A (.type u) →
        HasTypeC Δ a A →
        HasTypeC Δ b A →
        HasTypeC Δ (.path A a b) (.type u)
    | refl {Δ A a u} :
        HasTypeC Δ A (.type u) →
        HasTypeC Δ a A →
        HasTypeC Δ (.refl A a) (.path A a a)
    | transport {Δ A P a b q uTerm u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) P (.type v) →
        HasTypeC Δ a A →
        HasTypeC Δ b A →
        HasTypeC Δ q (.path A a b) →
        HasTypeC Δ uTerm (subst0 a P) →
        HasTypeC Δ (.transport A P a b q uTerm) (subst0 b P)
    | hsetUip {Δ A a b p q u} :
        IsHSetL A →
        HasTypeC Δ A (.type u) →
        HasTypeC Δ a A →
        HasTypeC Δ b A →
        HasTypeC Δ p (.path A a b) →
        HasTypeC Δ q (.path A a b) →
        HasTypeC Δ (.hsetUip A a b p q) (.path (.path A a b) p q)
    | conv {Δ t A B u} :
        HasTypeC Δ t A →
        ConvC Δ A B (.type u) →
        HasTypeC Δ t B

  inductive ConvC : Ctx → Term → Term → Term → Prop
    | refl {Δ t A} :
        HasTypeC Δ t A →
        ConvC Δ t t A
    | symm {Δ t u A} :
        ConvC Δ t u A →
        ConvC Δ u t A
    | trans {Δ t u v A} :
        ConvC Δ t u A →
        ConvC Δ u v A →
        ConvC Δ t v A
    | conv_ty {Δ t u A B k} :
        ConvC Δ t u A →
        ConvC Δ A B (.type k) →
        ConvC Δ t u B
    -- β-reductions
    | beta_pi {Δ A b B a u} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) b B →
        HasTypeC Δ a A →
        ConvC Δ (.app (.lam A b) a) (subst0 a b) (subst0 a B)
    | beta_fst {Δ A B a b u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) B (.type v) →
        HasTypeC Δ a A →
        HasTypeC Δ b (subst0 a B) →
        ConvC Δ (.fst (.pair a b)) a A
    | beta_snd {Δ A B a b u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) B (.type v) →
        HasTypeC Δ a A →
        HasTypeC Δ b (subst0 a B) →
        ConvC Δ (.snd (.pair a b)) b (subst0 a B)
    | beta_proj1 {Δ a A} :
        HasTypeC Δ a A →
        ConvC Δ (.proj1 (.mkRec1 a)) a A
    | beta_omega_true {Δ C t f v} :
        HasTypeC (.omega :: Δ) C (.type v) →
        HasTypeC Δ t (subst0 .otrue C) →
        HasTypeC Δ f (subst0 .ofalse C) →
        ConvC Δ (.omegaRec C t f .otrue) t (subst0 .otrue C)
    | beta_omega_false {Δ C t f v} :
        HasTypeC (.omega :: Δ) C (.type v) →
        HasTypeC Δ t (subst0 .otrue C) →
        HasTypeC Δ f (subst0 .ofalse C) →
        ConvC Δ (.omegaRec C t f .ofalse) f (subst0 .ofalse C)
    | beta_unit {Δ C u v} :
        HasTypeC (.unit :: Δ) C (.type v) →
        HasTypeC Δ u (subst0 .unitTT C) →
        ConvC Δ (.unitRec C u .unitTT) u (subst0 .unitTT C)
    | beta_bool_true {Δ C t f v} :
        HasTypeC (.bool :: Δ) C (.type v) →
        HasTypeC Δ t (subst0 .btrue C) →
        HasTypeC Δ f (subst0 .bfalse C) →
        ConvC Δ (.boolRec C t f .btrue) t (subst0 .btrue C)
    | beta_bool_false {Δ C t f v} :
        HasTypeC (.bool :: Δ) C (.type v) →
        HasTypeC Δ t (subst0 .btrue C) →
        HasTypeC Δ f (subst0 .bfalse C) →
        ConvC Δ (.boolRec C t f .bfalse) f (subst0 .bfalse C)
    | beta_nat_zero {Δ C z s v} :
        HasTypeC (.nat :: Δ) C (.type v) →
        HasTypeC Δ z (subst0 .nzero C) →
        HasTypeC Δ s (.pi .nat (.pi C (natStepTarget C))) →
        ConvC Δ (.natRec C z s .nzero) z (subst0 .nzero C)
    | beta_nat_succ {Δ C z s n v} :
        HasTypeC (.nat :: Δ) C (.type v) →
        HasTypeC Δ z (subst0 .nzero C) →
        HasTypeC Δ s (.pi .nat (.pi C (natStepTarget C))) →
        HasTypeC Δ n .nat →
        ConvC Δ (.natRec C z s (.nsucc n)) (.app (.app s n) (.natRec C z s n)) (subst0 (.nsucc n) C)
    | beta_transport {Δ A P a uTerm u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) P (.type v) →
        HasTypeC Δ a A →
        HasTypeC Δ uTerm (subst0 a P) →
        ConvC Δ (.transport A P a a (.refl A a) uTerm) uTerm (subst0 a P)
    -- η-rules (note: NO primitive proof-irrelevance rule for `El`!)
    | pi_eta {Δ f A B u} :
        HasTypeC Δ A (.type u) →
        HasTypeC Δ f (.pi A B) →
        ConvC Δ f (.lam A (.app (shift f) (.var 0))) (.pi A B)
    | sigma_eta {Δ p A B} :
        HasTypeC Δ p (.sigma A B) →
        ConvC Δ p (.pair (.fst p) (.snd p)) (.sigma A B)
    | rec1_eta {Δ r A} :
        HasTypeC Δ r (.rec1 A) →
        ConvC Δ r (.mkRec1 (.proj1 r)) (.rec1 A)
    /-- Judgmental η at the empty type (`η_⊥`). -/
    | empty_eta {Δ u v} :
        HasTypeC Δ u .empty →
        HasTypeC Δ v .empty →
        ConvC Δ u v .empty
    -- Congruences
    | cong_pi {Δ A A' B B' u v} :
        ConvC Δ A A' (.type u) →
        ConvC (A :: Δ) B B' (.type v) →
        ConvC Δ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_lam {Δ A A' b b' B u} :
        ConvC Δ A A' (.type u) →
        ConvC (A :: Δ) b b' B →
        ConvC Δ (.lam A b) (.lam A' b') (.pi A B)
    | cong_app {Δ f f' a a' A B} :
        ConvC Δ f f' (.pi A B) →
        ConvC Δ a a' A →
        ConvC Δ (.app f a) (.app f' a') (subst0 a B)
    | cong_sigma {Δ A A' B B' u v} :
        ConvC Δ A A' (.type u) →
        ConvC (A :: Δ) B B' (.type v) →
        ConvC Δ (.sigma A B) (.sigma A' B') (.type (max u v))
    | cong_pair {Δ A B a a' b b' u v} :
        HasTypeC Δ A (.type u) →
        HasTypeC (A :: Δ) B (.type v) →
        ConvC Δ a a' A →
        ConvC Δ b b' (subst0 a B) →
        ConvC Δ (.pair a b) (.pair a' b') (.sigma A B)
    | cong_fst {Δ p p' A B} :
        ConvC Δ p p' (.sigma A B) →
        ConvC Δ (.fst p) (.fst p') A
    | cong_snd {Δ p p' A B} :
        ConvC Δ p p' (.sigma A B) →
        ConvC Δ (.snd p) (.snd p') (subst0 (.fst p) B)
    | cong_rec1 {Δ A A' u} :
        ConvC Δ A A' (.type u) →
        ConvC Δ (.rec1 A) (.rec1 A') (.type u)
    | cong_mkRec1 {Δ a a' A} :
        ConvC Δ a a' A →
        ConvC Δ (.mkRec1 a) (.mkRec1 a') (.rec1 A)
    | cong_proj1 {Δ r r' A} :
        ConvC Δ r r' (.rec1 A) →
        ConvC Δ (.proj1 r) (.proj1 r') A
    | cong_omegaRec {Δ C C' t t' f f' p p' v} :
        ConvC (.omega :: Δ) C C' (.type v) →
        ConvC Δ t t' (subst0 .otrue C) →
        ConvC Δ f f' (subst0 .ofalse C) →
        ConvC Δ p p' .omega →
        ConvC Δ (.omegaRec C t f p) (.omegaRec C' t' f' p') (subst0 p C)
    | cong_emptyRec {Δ C C' e e' u} :
        ConvC Δ C C' (.type u) →
        ConvC Δ e e' .empty →
        ConvC Δ (.emptyRec C e) (.emptyRec C' e') C
    | cong_unitRec {Δ C C' u u' x x' v} :
        ConvC (.unit :: Δ) C C' (.type v) →
        ConvC Δ u u' (subst0 .unitTT C) →
        ConvC Δ x x' .unit →
        ConvC Δ (.unitRec C u x) (.unitRec C' u' x') (subst0 x C)
    | cong_boolRec {Δ C C' t t' f f' b b' v} :
        ConvC (.bool :: Δ) C C' (.type v) →
        ConvC Δ t t' (subst0 .btrue C) →
        ConvC Δ f f' (subst0 .bfalse C) →
        ConvC Δ b b' .bool →
        ConvC Δ (.boolRec C t f b) (.boolRec C' t' f' b') (subst0 b C)
    | cong_nsucc {Δ n n'} :
        ConvC Δ n n' .nat →
        ConvC Δ (.nsucc n) (.nsucc n') .nat
    | cong_natRec {Δ C C' z z' s s' n n' v} :
        ConvC (.nat :: Δ) C C' (.type v) →
        ConvC Δ z z' (subst0 .nzero C) →
        ConvC Δ s s' (.pi .nat (.pi C (natStepTarget C))) →
        ConvC Δ n n' .nat →
        ConvC Δ (.natRec C z s n) (.natRec C' z' s' n') (subst0 n C)
    | cong_path {Δ A A' a a' b b' u} :
        ConvC Δ A A' (.type u) →
        ConvC Δ a a' A →
        ConvC Δ b b' A →
        ConvC Δ (.path A a b) (.path A' a' b') (.type u)
    | cong_refl {Δ A A' a a' u} :
        ConvC Δ A A' (.type u) →
        ConvC Δ a a' A →
        ConvC Δ (.refl A a) (.refl A' a') (.path A a a)
    | cong_transport {Δ A A' P P' a a' b b' q q' uTerm uTerm' u v} :
        ConvC Δ A A' (.type u) →
        ConvC (A :: Δ) P P' (.type v) →
        ConvC Δ a a' A →
        ConvC Δ b b' A →
        ConvC Δ q q' (.path A a b) →
        ConvC Δ uTerm uTerm' (subst0 a P) →
        ConvC Δ (.transport A P a b q uTerm) (.transport A' P' a' b' q' uTerm') (subst0 b P)
    | cong_hsetUip {Δ A A' a a' b b' p p' q q' u} :
        IsHSetL A →
        ConvC Δ A A' (.type u) →
        ConvC Δ a a' A →
        ConvC Δ b b' A →
        ConvC Δ p p' (.path A a b) →
        ConvC Δ q q' (.path A a b) →
        ConvC Δ (.hsetUip A a b p q) (.hsetUip A' a' b' p' q') (.path (.path A a b) p q)
end

/-! ### Admissibility of Renaming (Weakening) and Substitution -/

mutual
  theorem HasTypeC.ren {Γ Δ t A} (h : HasTypeC Γ t A) {ρ : Nat → Nat} (hρ : RenOk ρ Γ Δ) :
      HasTypeC Δ (CcttL.ren ρ t) (CcttL.ren ρ A) := by
    match h with
    | .var hx => exact .var (hρ _ _ hx)
    | .type => exact .type
    | .omega => exact .omega
    | .otrue => exact .otrue
    | .ofalse => exact .ofalse
    | .omegaRec hC ht hf hp =>
      rw [subst0_ren]
      exact .omegaRec (hC.ren (renOk_lift hρ .omega))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hp.ren hρ)
    | .empty => exact .empty
    | .emptyRec hC he => exact .emptyRec (hC.ren hρ) (he.ren hρ)
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .unitRec hC hu hx =>
      rw [subst0_ren]
      exact .unitRec (hC.ren (renOk_lift hρ .unit))
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hx.ren hρ)
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec hC ht hf hb =>
      rw [subst0_ren]
      exact .boolRec (hC.ren (renOk_lift hρ .bool))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hb.ren hρ)
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc (hn.ren hρ)
    | .natRec hC hz hs hn =>
      rw [subst0_ren]
      exact .natRec (hC.ren (renOk_lift hρ .nat))
        (by have htmp := hz.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hs.ren hρ; dsimp only [CcttL.ren, CcttL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
        (hn.ren hρ)
    | .pi hA hB => exact .pi (hA.ren hρ) (hB.ren (renOk_lift hρ _))
    | .lam hA hb => exact .lam (hA.ren hρ) (hb.ren (renOk_lift hρ _))
    | .app hf ha =>
      rw [subst0_ren]
      exact .app (hf.ren hρ) (ha.ren hρ)
    | .sigma hA hB => exact .sigma (hA.ren hρ) (hB.ren (renOk_lift hρ _))
    | .pair hA hB ha hb =>
      exact .pair (hA.ren hρ) (hB.ren (renOk_lift hρ _)) (ha.ren hρ)
        (by have htmp := hb.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .fst hp => exact .fst (hp.ren hρ)
    | .snd hp =>
      rw [subst0_ren]
      exact .snd (hp.ren hρ)
    | .rec1 hA => exact .rec1 (hA.ren hρ)
    | .mkRec1 ha => exact .mkRec1 (ha.ren hρ)
    | .proj1 hr => exact .proj1 (hr.ren hρ)
    | .path hA ha hb => exact .path (hA.ren hρ) (ha.ren hρ) (hb.ren hρ)
    | .refl hA ha => exact .refl (hA.ren hρ) (ha.ren hρ)
    | .transport hA hP ha hb hq hu =>
      rw [subst0_ren]
      exact .transport (hA.ren hρ) (hP.ren (renOk_lift hρ _)) (ha.ren hρ) (hb.ren hρ) (hq.ren hρ)
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .hsetUip hSet hA ha hb hp hq =>
      exact .hsetUip hSet.ren (hA.ren hρ) (ha.ren hρ) (hb.ren hρ) (hp.ren hρ) (hq.ren hρ)
    | .conv ht hAB => exact .conv (ht.ren hρ) (hAB.ren hρ)

  theorem ConvC.ren {Γ Δ t u A} (h : ConvC Γ t u A) {ρ : Nat → Nat} (hρ : RenOk ρ Γ Δ) :
      ConvC Δ (CcttL.ren ρ t) (CcttL.ren ρ u) (CcttL.ren ρ A) := by
    match h with
    | .refl ht => exact .refl (ht.ren hρ)
    | .symm h1 => exact .symm (h1.ren hρ)
    | .trans h1 h2 => exact .trans (h1.ren hρ) (h2.ren hρ)
    | .conv_ty h1 h2 => exact .conv_ty (h1.ren hρ) (h2.ren hρ)
    | .beta_pi hA hb ha =>
      rw [subst0_ren, subst0_ren]
      exact .beta_pi (hA.ren hρ) (hb.ren (renOk_lift hρ _)) (ha.ren hρ)
    | .beta_fst hA hB ha hb =>
      exact .beta_fst (hA.ren hρ) (hB.ren (renOk_lift hρ _)) (ha.ren hρ)
        (by have htmp := hb.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_snd hA hB ha hb =>
      rw [subst0_ren]
      exact .beta_snd (hA.ren hρ) (hB.ren (renOk_lift hρ _)) (ha.ren hρ)
        (by have htmp := hb.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_proj1 ha => exact .beta_proj1 (ha.ren hρ)
    | .beta_omega_true hC ht hf =>
      rw [subst0_ren]
      exact .beta_omega_true (hC.ren (renOk_lift hρ .omega))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_omega_false hC ht hf =>
      rw [subst0_ren]
      exact .beta_omega_false (hC.ren (renOk_lift hρ .omega))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_unit hC hu =>
      rw [subst0_ren]
      exact .beta_unit (hC.ren (renOk_lift hρ .unit))
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_bool_true hC ht hf =>
      rw [subst0_ren]
      exact .beta_bool_true (hC.ren (renOk_lift hρ .bool))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_bool_false hC ht hf =>
      rw [subst0_ren]
      exact .beta_bool_false (hC.ren (renOk_lift hρ .bool))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_nat_zero hC hz hs =>
      rw [subst0_ren]
      exact .beta_nat_zero (hC.ren (renOk_lift hρ .nat))
        (by have htmp := hz.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hs.ren hρ; dsimp only [CcttL.ren, CcttL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
    | .beta_nat_succ hC hz hs hn =>
      rw [subst0_ren]
      exact .beta_nat_succ (hC.ren (renOk_lift hρ .nat))
        (by have htmp := hz.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hs.ren hρ; dsimp only [CcttL.ren, CcttL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
        (hn.ren hρ)
    | .beta_transport hA hP ha hu =>
      rw [subst0_ren]
      exact .beta_transport (hA.ren hρ) (hP.ren (renOk_lift hρ _)) (ha.ren hρ)
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .pi_eta (f := f) hA hf =>
      have hshift : CcttL.ren (liftRen ρ) (shift f) = shift (CcttL.ren ρ f) := by
        dsimp only [shift]; rw [ren_comp, ren_comp]
        exact ren_ext (fun _ => rfl) f
      dsimp only [CcttL.ren, liftRen]; rw [hshift]; exact ConvC.pi_eta (hA.ren hρ) (hf.ren hρ)
    | .sigma_eta hp => exact .sigma_eta (hp.ren hρ)
    | .rec1_eta hr => exact .rec1_eta (hr.ren hρ)
    | .empty_eta hu hv => exact .empty_eta (hu.ren hρ) (hv.ren hρ)
    | .cong_pi hA hB => exact .cong_pi (hA.ren hρ) (hB.ren (renOk_lift hρ _))
    | .cong_lam hA hb => exact .cong_lam (hA.ren hρ) (hb.ren (renOk_lift hρ _))
    | .cong_app hf ha =>
      rw [subst0_ren]
      exact .cong_app (hf.ren hρ) (ha.ren hρ)
    | .cong_sigma hA hB => exact .cong_sigma (hA.ren hρ) (hB.ren (renOk_lift hρ _))
    | .cong_pair hA hB ha hb =>
      exact .cong_pair (hA.ren hρ) (hB.ren (renOk_lift hρ _)) (ha.ren hρ)
        (by have htmp := hb.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .cong_fst hp => exact .cong_fst (hp.ren hρ)
    | .cong_snd hp =>
      rw [subst0_ren]
      exact .cong_snd (hp.ren hρ)
    | .cong_rec1 hA => exact .cong_rec1 (hA.ren hρ)
    | .cong_mkRec1 ha => exact .cong_mkRec1 (ha.ren hρ)
    | .cong_proj1 hr => exact .cong_proj1 (hr.ren hρ)
    | .cong_omegaRec hC ht hf hp =>
      rw [subst0_ren]
      exact .cong_omegaRec (hC.ren (renOk_lift hρ .omega))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hp.ren hρ)
    | .cong_emptyRec hC he => exact .cong_emptyRec (hC.ren hρ) (he.ren hρ)
    | .cong_unitRec hC hu hx =>
      rw [subst0_ren]
      exact .cong_unitRec (hC.ren (renOk_lift hρ .unit))
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hx.ren hρ)
    | .cong_boolRec hC ht hf hb =>
      rw [subst0_ren]
      exact .cong_boolRec (hC.ren (renOk_lift hρ .bool))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hb.ren hρ)
    | .cong_nsucc hn => exact .cong_nsucc (hn.ren hρ)
    | .cong_natRec hC hz hs hn =>
      rw [subst0_ren]
      exact .cong_natRec (hC.ren (renOk_lift hρ .nat))
        (by have htmp := hz.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hs.ren hρ; dsimp only [CcttL.ren, CcttL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
        (hn.ren hρ)
    | .cong_path hA ha hb => exact .cong_path (hA.ren hρ) (ha.ren hρ) (hb.ren hρ)
    | .cong_refl hA ha => exact .cong_refl (hA.ren hρ) (ha.ren hρ)
    | .cong_transport hA hP ha hb hq hu =>
      rw [subst0_ren]
      exact .cong_transport (hA.ren hρ) (hP.ren (renOk_lift hρ _))
        (ha.ren hρ) (hb.ren hρ) (hq.ren hρ)
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .cong_hsetUip hSet hA ha hb hp hq =>
      exact .cong_hsetUip hSet.ren (hA.ren hρ) (ha.ren hρ) (hb.ren hρ) (hp.ren hρ) (hq.ren hρ)
end

theorem HasTypeC.weaken {Δ t A B} (h : HasTypeC Δ t A) :
    HasTypeC (B :: Δ) (shift t) (shift A) :=
  h.ren (renOk_shift Δ B)

theorem ConvC.weaken {Δ t u A B} (h : ConvC Δ t u A) :
    ConvC (B :: Δ) (shift t) (shift u) (shift A) :=
  h.ren (renOk_shift Δ B)

/-! ### Derived Strict Proposition Layer (`El`, `elTrue`, `elFalseElim`) -/

/-- Strict proof decoding of `p : Ω`:
    `El p := record { holds : (p ≡ false) → ⊥ }`.
    Note: `El` is a *definition*, not a primitive constructor of `CcttL`. -/
def El (p : Term) : Term :=
  .rec1 (.pi (.path .omega p .ofalse) .empty)

theorem IsHSetL.el (p : Term) : IsHSetL (El p) :=
  .rec1 (.pi .empty)

theorem ren_El (ρ : Nat → Nat) (p : Term) : ren ρ (El p) = El (ren ρ p) := rfl

theorem subst_El (σ : Nat → Term) (p : Term) : subst σ (El p) = El (subst σ p) := rfl

theorem HasTypeC.el {Δ p} (hp : HasTypeC Δ p .omega) :
    HasTypeC Δ (CcttL.El p) (.type 0) :=
  .rec1 (.pi (.path .omega hp .ofalse) .empty)

theorem ConvC.cong_El {Δ p p'} (hp : ConvC Δ p p' .omega) :
    ConvC Δ (CcttL.El p) (CcttL.El p') (.type 0) :=
  .cong_rec1 (.cong_pi (.cong_path (.refl .omega) hp (.refl .ofalse)) (.refl .empty))

/-- **Core Lemma (Judgmental Proof Irrelevance of `El p`):**
    Any two terms `u, v : El p` are judgmentally equal in `CcttL`, derived
    purely from `rec1_eta`, `pi_eta`, `empty_eta` (`η_⊥`), and congruence. -/
theorem el_proof_irrel {Δ p u v}
    (hp : HasTypeC Δ p .omega)
    (hu : HasTypeC Δ u (El p))
    (hv : HasTypeC Δ v (El p)) :
    ConvC Δ u v (El p) := by
  let A : Term := .path .omega p .ofalse
  have hA : HasTypeC Δ A (.type 0) := .path .omega hp .ofalse
  have hpu : HasTypeC Δ (.proj1 u) (.pi A .empty) := .proj1 hu
  have hpv : HasTypeC Δ (.proj1 v) (.pi A .empty) := .proj1 hv
  -- Step 1: Under `x : A`, both `(proj1 u) x` and `(proj1 v) x` have type `⊥`.
  have hxu : HasTypeC (A :: Δ) (.app (shift (.proj1 u)) (.var 0)) .empty := by
    have h1 := hpu.weaken (B := A)
    have h2 : HasTypeC (A :: Δ) (.var 0) (shift A) := .var rfl
    exact .app h1 h2
  have hxv : HasTypeC (A :: Δ) (.app (shift (.proj1 v)) (.var 0)) .empty := by
    have h1 := hpv.weaken (B := A)
    have h2 : HasTypeC (A :: Δ) (.var 0) (shift A) := .var rfl
    exact .app h1 h2
  -- Step 2: By `η_⊥` (`empty_eta`), the applications are judgmentally equal.
  have hbody : ConvC (A :: Δ)
      (.app (shift (.proj1 u)) (.var 0))
      (.app (shift (.proj1 v)) (.var 0))
      .empty := .empty_eta hxu hxv
  -- Step 3: By `cong_lam` and `pi_eta`, `proj1 u ≡ proj1 v`.
  have hlam : ConvC Δ
      (.lam A (.app (shift (.proj1 u)) (.var 0)))
      (.lam A (.app (shift (.proj1 v)) (.var 0)))
      (.pi A .empty) := .cong_lam (.refl hA) hbody
  have hproj : ConvC Δ (.proj1 u) (.proj1 v) (.pi A .empty) :=
    .trans (.pi_eta hA hpu) (.trans hlam (.symm (.pi_eta hA hpv)))
  -- Step 4: By `cong_mkRec1` and `rec1_eta`, `u ≡ v : El p`.
  exact .trans (.rec1_eta hu) (.trans (.cong_mkRec1 hproj) (.symm (.rec1_eta hv)))

/-- Discriminating family `P : Ω → Type 0` mapping `otrue ↦ unit`, `ofalse ↦ empty`. -/
def omegaDisc : Term := .omegaRec (.type 0) .unit .empty (.var 0)

/-- Constructed proof term of `El otrue` using `omegaRec` and `transport`. -/
def elTrue : Term :=
  .mkRec1 (.lam (.path .omega .otrue .ofalse)
    (.transport .omega omegaDisc .otrue .ofalse (.var 0) .unitTT))

theorem ren_elTrue (ρ : Nat → Nat) : ren ρ elTrue = elTrue := rfl
theorem subst_elTrue (σ : Nat → Term) : subst σ elTrue = elTrue := rfl

theorem HasTypeC.elTrue {Δ} : HasTypeC Δ CcttL.elTrue (CcttL.El .otrue) := by
  have hP : HasTypeC (.omega :: .path .omega .otrue .ofalse :: Δ) omegaDisc (.type 0) :=
    .omegaRec .type .unit .empty (.var rfl)
  have hPtrue : ConvC (.path .omega .otrue .ofalse :: Δ)
      (subst0 .otrue omegaDisc) .unit (.type 0) :=
    .beta_omega_true .type .unit .empty
  have hPfalse : ConvC (.path .omega .otrue .ofalse :: Δ)
      (subst0 .ofalse omegaDisc) .empty (.type 0) :=
    .beta_omega_false .type .unit .empty
  have htr : HasTypeC (.path .omega .otrue .ofalse :: Δ)
      (.transport .omega omegaDisc .otrue .ofalse (.var 0) .unitTT)
      (subst0 .ofalse omegaDisc) :=
    .transport .omega hP .otrue .ofalse (.var rfl) (.conv .unitTT (.symm hPtrue))
  exact .mkRec1 (.lam (.path .omega .otrue .ofalse) (.conv htr hPfalse))

/-- Constructed elimination of `El ofalse` into any type `C`. -/
def elFalseElim (C h : Term) : Term :=
  .emptyRec C (.app (.proj1 h) (.refl .omega .ofalse))

theorem HasTypeC.elFalseElim {Δ C h u}
    (hC : HasTypeC Δ C (.type u))
    (hh : HasTypeC Δ h (CcttL.El .ofalse)) :
    HasTypeC Δ (CcttL.elFalseElim C h) C :=
  .emptyRec hC (.app (.proj1 hh) (.refl .omega .ofalse))

theorem ConvC.cong_elFalseElim {Δ C C' h h' u}
    (hC : ConvC Δ C C' (.type u))
    (hh : ConvC Δ h h' (CcttL.El .ofalse)) :
    ConvC Δ (CcttL.elFalseElim C h) (CcttL.elFalseElim C' h') C :=
  .cong_emptyRec hC (.cong_app (.cong_proj1 hh) (.refl (.refl .omega .ofalse)))

/-! ### Derived Cubical Path Operations (Symmetry & Composition / hcom on hSets) -/

/-- Path symmetry derived via `transport`: `path A a b → path A b a`. -/
def pathSym (A a b q : Term) : Term :=
  .transport A (.path (shift A) (.var 0) (shift a)) a b q (.refl A a)

theorem HasTypeC.pathSym {Δ A a b q u}
    (hA : HasTypeC Δ A (.type u))
    (ha : HasTypeC Δ a A)
    (hb : HasTypeC Δ b A)
    (hq : HasTypeC Δ q (.path A a b)) :
    HasTypeC Δ (CcttL.pathSym A a b q) (.path A b a) := by
  have hP : HasTypeC (A :: Δ) (.path (shift A) (.var 0) (shift a)) (.type u) :=
    .path hA.weaken (.var rfl) ha.weaken
  have hsubA : subst0 a (.path (shift A) (.var 0) (shift a)) = .path A a a := by
    dsimp only [subst0, subst, sub0]
    exact congrArg (fun X => Term.path X a (subst (sub0 a) (shift a))) (subst0_shift a A) |>.trans
      (congrArg (Term.path A a) (subst0_shift a a))
  have hsubB : subst0 b (.path (shift A) (.var 0) (shift a)) = .path A b a := by
    dsimp only [subst0, subst, sub0]
    exact congrArg (fun X => Term.path X b (subst (sub0 b) (shift a))) (subst0_shift b A) |>.trans
      (congrArg (Term.path A b) (subst0_shift b a))
  have htr := HasTypeC.transport hA hP ha hb hq (hsubA ▸ HasTypeC.refl hA ha)
  exact hsubB ▸ htr

/-- Path composition (`hcom` on hSet paths) derived via `transport`:
    `path A a b → path A b c → path A a c`. -/
def pathTrans (A a b c p q : Term) : Term :=
  .transport A (.path (shift A) (shift a) (.var 0)) b c q p

theorem HasTypeC.pathTrans {Δ A a b c p q u}
    (hA : HasTypeC Δ A (.type u))
    (ha : HasTypeC Δ a A)
    (hb : HasTypeC Δ b A)
    (hc : HasTypeC Δ c A)
    (hp : HasTypeC Δ p (.path A a b))
    (hq : HasTypeC Δ q (.path A b c)) :
    HasTypeC Δ (CcttL.pathTrans A a b c p q) (.path A a c) := by
  have hP : HasTypeC (A :: Δ) (.path (shift A) (shift a) (.var 0)) (.type u) :=
    .path hA.weaken ha.weaken (.var rfl)
  have hsubB : subst0 b (.path (shift A) (shift a) (.var 0)) = .path A a b := by
    dsimp only [subst0, subst, sub0]
    exact congrArg (fun X => Term.path X (subst (sub0 b) (shift a)) b) (subst0_shift b A) |>.trans
      (congrArg (fun Y => Term.path A Y b) (subst0_shift b a))
  have hsubC : subst0 c (.path (shift A) (shift a) (.var 0)) = .path A a c := by
    dsimp only [subst0, subst, sub0]
    exact congrArg (fun X => Term.path X (subst (sub0 c) (shift a)) c) (subst0_shift c A) |>.trans
      (congrArg (fun Y => Term.path A Y c) (subst0_shift c a))
  have htr := HasTypeC.transport hA hP hb hc hq (hsubB ▸ hp)
  exact hsubC ▸ htr

end CcttL
end CicCubical
