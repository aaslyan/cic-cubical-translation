import CicCubical.CicL
import CicCubical.CcttL

/-!
# Bidirectional Stratum L Translation (`TransL`) — Theorem 1

Defines the syntactic translations between `CicL` and `CcttL`:
- `fwdL : CicL.Term → CcttL.Term` (`Prop ↦ Ω`, `prf p ↦ El p`, `Eq ↦ Path`, ...)
- `bwdL : CcttL.Term → CicL.Term` (`Ω ↦ Prop`, `Path ↦ Eq`, `transport ↦ eqRec`, ...)

Proves:
- **Theorem 1a (`fwdL_sound`, `fwdL_conv_sound`)**: Forward typing & conversion
  soundness `CicL → CcttL`. Notably, `CicL.Conv.prf_irrel` is discharged by the
  derived theorem `CcttL.el_proof_irrel` (from `rec1_eta + pi_eta + empty_eta`).
- **Theorem 1b (`bwdL_sound`, `bwdL_conv_sound`)**: Reverse typing & conversion
  soundness `CcttL → CicL`.
- **Theorem 1c (`conservativityL_cic`, `conservativityL_cctt`, `conservativityL`)**:
  Bidirectional logical conservativity on closed Stratum L propositions.

Purely constructive (zero axioms).
-/

namespace CicCubical
namespace TransL

/-! ### Forward Translation (`CicL → CcttL`) -/

def fwdL : CicL.Term → CcttL.Term
  | .var x => .var x
  | .type u => .type u
  | .prop => .omega
  | .pTrue => .otrue
  | .pFalse => .ofalse
  | .propRec C t f p => .omegaRec (fwdL C) (fwdL t) (fwdL f) (fwdL p)
  | .prf p => CcttL.El (fwdL p)
  | .prfTrue => CcttL.elTrue
  | .prfFalseElim C h => CcttL.elFalseElim (fwdL C) (fwdL h)
  | .empty => .empty
  | .emptyRec C e => .emptyRec (fwdL C) (fwdL e)
  | .unit => .unit
  | .unitTT => .unitTT
  | .unitRec C u x => .unitRec (fwdL C) (fwdL u) (fwdL x)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec C t f b => .boolRec (fwdL C) (fwdL t) (fwdL f) (fwdL b)
  | .nat => .nat
  | .nzero => .nzero
  | .nsucc n => .nsucc (fwdL n)
  | .natRec C z s n => .natRec (fwdL C) (fwdL z) (fwdL s) (fwdL n)
  | .pi A B => .pi (fwdL A) (fwdL B)
  | .lam A b => .lam (fwdL A) (fwdL b)
  | .app f a => .app (fwdL f) (fwdL a)
  | .sigma A B => .sigma (fwdL A) (fwdL B)
  | .pair a b => .pair (fwdL a) (fwdL b)
  | .fst p => .fst (fwdL p)
  | .snd p => .snd (fwdL p)
  | .rec1 A => .rec1 (fwdL A)
  | .mkRec1 a => .mkRec1 (fwdL a)
  | .proj1 r => .proj1 (fwdL r)
  | .eq A a b => .path (fwdL A) (fwdL a) (fwdL b)
  | .refl A a => .refl (fwdL A) (fwdL a)
  | .eqRec A P a b q u => .transport (fwdL A) (fwdL P) (fwdL a) (fwdL b) (fwdL q) (fwdL u)
  | .uip A a b p q => .hsetUip (fwdL A) (fwdL a) (fwdL b) (fwdL p) (fwdL q)

def fwdCtx (Γ : CicL.Ctx) : CcttL.Ctx := Γ.map fwdL

theorem liftRen_eq (ρ : Nat → Nat) : ∀ x, CicL.liftRen ρ x = CcttL.liftRen ρ x
  | 0 => rfl
  | _ + 1 => rfl

theorem fwdL_ren (ρ : Nat → Nat) : ∀ t, fwdL (CicL.ren ρ t) = CcttL.ren ρ (fwdL t) := by
  intro t
  induction t generalizing ρ with
  | var x => rfl
  | type u => rfl
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihC, iht, ihf, ihp]
    exact congrArg (fun X => CcttL.Term.omegaRec X _ _ _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL C))
  | prf p ihp =>
    dsimp only [CicL.ren, fwdL]; rw [CcttL.ren_El, ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh =>
    dsimp only [CicL.ren, fwdL, CcttL.elFalseElim, CcttL.ren]; rw [ihC, ihh]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihC, ihu, ihx]
    exact congrArg (fun X => CcttL.Term.unitRec X _ _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL C))
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihC, iht, ihf, ihb]
    exact congrArg (fun X => CcttL.Term.boolRec X _ _ _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL C))
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihC, ihz, ihs, ihn]
    exact congrArg (fun X => CcttL.Term.natRec X _ _ _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL C))
  | pi A B ihA ihB =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, ihB]
    exact congrArg (CcttL.Term.pi _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL B))
  | lam A b ihA ihb =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, ihb]
    exact congrArg (CcttL.Term.lam _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL b))
  | app f a ihf iha => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihf, iha]
  | sigma A B ihA ihB =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, ihB]
    exact congrArg (CcttL.Term.sigma _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL B))
  | pair a b iha ihb => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [iha, ihb]
  | fst p ihp => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihp]
  | snd p ihp => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihp]
  | rec1 A ihA => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA]
  | mkRec1 a iha => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [iha]
  | proj1 r ihr => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihr]
  | eq A a b ihA iha ihb => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, ihP, iha, ihb, ihq, ihu]
    exact congrArg (fun X => CcttL.Term.transport _ X _ _ _ _) (CcttL.ren_ext (liftRen_eq ρ) (fwdL P))
  | uip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [CicL.ren, fwdL, CcttL.ren]; rw [ihA, iha, ihb, ihp, ihq]

theorem fwdL_shift (t : CicL.Term) : fwdL (CicL.shift t) = CcttL.shift (fwdL t) :=
  fwdL_ren (· + 1) t

theorem fwdL_liftSub (σ : Nat → CicL.Term) :
    ∀ x, fwdL (CicL.liftSub σ x) = CcttL.liftSub (fun n => fwdL (σ n)) x
  | 0 => rfl
  | n + 1 => fwdL_shift (σ n)

theorem fwdL_subst (σ : Nat → CicL.Term) :
    ∀ t, fwdL (CicL.subst σ t) = CcttL.subst (fun x => fwdL (σ x)) (fwdL t) := by
  intro t
  induction t generalizing σ with
  | var x => rfl
  | type u => rfl
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihC, iht, ihf, ihp]
    exact congrArg (fun X => CcttL.Term.omegaRec X _ _ _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL C))
  | prf p ihp => dsimp only [CicL.subst, fwdL]; rw [CcttL.subst_El, ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh =>
    dsimp only [CicL.subst, fwdL, CcttL.elFalseElim, CcttL.subst]; rw [ihC, ihh]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihC, ihu, ihx]
    exact congrArg (fun X => CcttL.Term.unitRec X _ _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL C))
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihC, iht, ihf, ihb]
    exact congrArg (fun X => CcttL.Term.boolRec X _ _ _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL C))
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihC, ihz, ihs, ihn]
    exact congrArg (fun X => CcttL.Term.natRec X _ _ _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL C))
  | pi A B ihA ihB =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, ihB]
    exact congrArg (CcttL.Term.pi _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL B))
  | lam A b ihA ihb =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, ihb]
    exact congrArg (CcttL.Term.lam _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL b))
  | app f a ihf iha => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihf, iha]
  | sigma A B ihA ihB =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, ihB]
    exact congrArg (CcttL.Term.sigma _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL B))
  | pair a b iha ihb => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [iha, ihb]
  | fst p ihp => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihp]
  | snd p ihp => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihp]
  | rec1 A ihA => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA]
  | mkRec1 a iha => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [iha]
  | proj1 r ihr => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihr]
  | eq A a b ihA iha ihb => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, ihP, iha, ihb, ihq, ihu]
    exact congrArg (fun X => CcttL.Term.transport _ X _ _ _ _) (CcttL.subst_ext (fwdL_liftSub σ) (fwdL P))
  | uip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [CicL.subst, fwdL, CcttL.subst]; rw [ihA, iha, ihb, ihp, ihq]

theorem fwdL_subst0 (a b : CicL.Term) :
    fwdL (CicL.subst0 a b) = CcttL.subst0 (fwdL a) (fwdL b) := by
  dsimp only [CicL.subst0, CcttL.subst0]; rw [fwdL_subst]
  apply CcttL.subst_ext
  intro x
  cases x <;> rfl

theorem fwdL_natStepTarget (C : CicL.Term) :
    fwdL (CicL.natStepTarget C) = CcttL.natStepTarget (fwdL C) := by
  dsimp only [CicL.natStepTarget, CcttL.natStepTarget]; rw [fwdL_subst]
  apply CcttL.subst_ext
  intro x
  cases x <;> rfl

theorem lookup_fwdCtx {Γ : CicL.Ctx} {x : Nat} {A : CicL.Term}
    (h : CicL.lookup Γ x = some A) :
    CcttL.lookup (fwdCtx Γ) x = some (fwdL A) := by
  induction Γ generalizing x A with
  | nil => cases h
  | cons B Γ ih =>
    cases x with
    | zero =>
      dsimp only [CicL.lookup] at h
      injection h with h
      subst h
      dsimp only [fwdCtx, List.map, CcttL.lookup]
      exact congrArg some (fwdL_shift B).symm
    | succ n =>
      dsimp only [CicL.lookup] at h
      cases hln : CicL.lookup Γ n with
      | none => rw [hln] at h; cases h
      | some T =>
        rw [hln] at h
        dsimp only [Option.map] at h
        injection h with h
        subst h
        dsimp only [fwdCtx, List.map, CcttL.lookup]
        rw [fwdL_shift]
        change (CcttL.lookup (fwdCtx Γ) n).map CcttL.shift = some (CcttL.shift (fwdL T))
        rw [ih hln]
        rfl

/-! ### Theorem 1a: Forward Soundness (`CicL → CcttL`) -/

theorem fwdL_isHSetL {A : CicL.Term} (h : CicL.IsHSetL A) : CcttL.IsHSetL (fwdL A) := by
  induction h with
  | prop => exact .omega
  | prf => exact CcttL.IsHSetL.el _
  | empty => exact .empty
  | unit => exact .unit
  | bool => exact .bool
  | nat => exact .nat
  | pi _ ihB => exact .pi ihB
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | rec1 _ ihA => exact .rec1 ihA
  | eq _ ihA => exact .path ihA

mutual
  /-- **Theorem 1a (Forward Typing Soundness):**
      Every well-typed `CicL` derivation translates to a well-typed `CcttL` derivation. -/
  theorem fwdL_sound {Γ t A} (h : CicL.HasType Γ t A) :
      CcttL.HasTypeC (fwdCtx Γ) (fwdL t) (fwdL A) := by
    match h with
    | .var hx => exact .var (lookup_fwdCtx hx)
    | .type => exact .type
    | .prop => exact .omega
    | .pTrue => exact .otrue
    | .pFalse => exact .ofalse
    | .propRec hC ht hf hp =>
      rw [fwdL_subst0]
      exact .omegaRec (fwdL_sound hC)
        (by have htmp := fwdL_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
        (fwdL_sound hp)
    | .prf hp => exact .el (fwdL_sound hp)
    | .prfTrue => exact .elTrue
    | .prfFalseElim hC hh => exact .elFalseElim (fwdL_sound hC) (fwdL_sound hh)
    | .empty => exact .empty
    | .emptyRec hC he => exact .emptyRec (fwdL_sound hC) (fwdL_sound he)
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .unitRec hC hu hx =>
      rw [fwdL_subst0]
      exact .unitRec (fwdL_sound hC)
        (by have htmp := fwdL_sound hu; rw [fwdL_subst0] at htmp; exact htmp)
        (fwdL_sound hx)
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec hC ht hf hb =>
      rw [fwdL_subst0]
      exact .boolRec (fwdL_sound hC)
        (by have htmp := fwdL_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
        (fwdL_sound hb)
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc (fwdL_sound hn)
    | .natRec hC hz hs hn =>
      rw [fwdL_subst0]
      exact .natRec (fwdL_sound hC)
        (by have htmp := fwdL_sound hz; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hs; dsimp only [fwdL] at htmp; rw [fwdL_natStepTarget] at htmp; exact htmp)
        (fwdL_sound hn)
    | .pi hA hB => exact .pi (fwdL_sound hA) (fwdL_sound hB)
    | .lam hA hb => exact .lam (fwdL_sound hA) (fwdL_sound hb)
    | .app hf ha =>
      rw [fwdL_subst0]
      exact .app (fwdL_sound hf) (fwdL_sound ha)
    | .sigma hA hB => exact .sigma (fwdL_sound hA) (fwdL_sound hB)
    | .pair hA hB ha hb =>
      exact .pair (fwdL_sound hA) (fwdL_sound hB) (fwdL_sound ha)
        (by have htmp := fwdL_sound hb; rw [fwdL_subst0] at htmp; exact htmp)
    | .fst hp => exact .fst (fwdL_sound hp)
    | .snd hp =>
      rw [fwdL_subst0]
      exact .snd (fwdL_sound hp)
    | .rec1 hA => exact .rec1 (fwdL_sound hA)
    | .mkRec1 ha => exact .mkRec1 (fwdL_sound ha)
    | .proj1 hr => exact .proj1 (fwdL_sound hr)
    | .eq hA ha hb => exact .path (fwdL_sound hA) (fwdL_sound ha) (fwdL_sound hb)
    | .refl hA ha => exact .refl (fwdL_sound hA) (fwdL_sound ha)
    | .eqRec hA hP ha hb hq hu =>
      rw [fwdL_subst0]
      exact .transport (fwdL_sound hA) (fwdL_sound hP) (fwdL_sound ha) (fwdL_sound hb)
        (fwdL_sound hq) (by have htmp := fwdL_sound hu; rw [fwdL_subst0] at htmp; exact htmp)
    | .uip hSet hA ha hb hp hq =>
      exact .hsetUip (fwdL_isHSetL hSet) (fwdL_sound hA) (fwdL_sound ha) (fwdL_sound hb)
        (fwdL_sound hp) (fwdL_sound hq)
    | .conv ht hAB => exact .conv (fwdL_sound ht) (fwdL_conv_sound hAB)

  /-- **Theorem 1a (Forward Conversion Soundness):**
      Every judgmental conversion in `CicL` (including `prf_irrel`) translates to a
      judgmental conversion in `CcttL`. -/
  theorem fwdL_conv_sound {Γ t u A} (h : CicL.Conv Γ t u A) :
      CcttL.ConvC (fwdCtx Γ) (fwdL t) (fwdL u) (fwdL A) := by
    match h with
    | .refl ht => exact .refl (fwdL_sound ht)
    | .symm h1 => exact .symm (fwdL_conv_sound h1)
    | .trans h1 h2 => exact .trans (fwdL_conv_sound h1) (fwdL_conv_sound h2)
    | .conv_ty h1 h2 => exact .conv_ty (fwdL_conv_sound h1) (fwdL_conv_sound h2)
    | .beta_pi hA hb ha =>
      rw [fwdL_subst0, fwdL_subst0]
      exact .beta_pi (fwdL_sound hA) (fwdL_sound hb) (fwdL_sound ha)
    | .beta_fst hA hB ha hb =>
      exact .beta_fst (fwdL_sound hA) (fwdL_sound hB) (fwdL_sound ha)
        (by have htmp := fwdL_sound hb; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_snd hA hB ha hb =>
      rw [fwdL_subst0]
      exact .beta_snd (fwdL_sound hA) (fwdL_sound hB) (fwdL_sound ha)
        (by have htmp := fwdL_sound hb; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_proj1 ha => exact .beta_proj1 (fwdL_sound ha)
    | .beta_prop_true hC ht hf =>
      rw [fwdL_subst0]
      exact .beta_omega_true (fwdL_sound hC)
        (by have htmp := fwdL_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_prop_false hC ht hf =>
      rw [fwdL_subst0]
      exact .beta_omega_false (fwdL_sound hC)
        (by have htmp := fwdL_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_unit hC hu =>
      rw [fwdL_subst0]
      exact .beta_unit (fwdL_sound hC)
        (by have htmp := fwdL_sound hu; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_bool_true hC ht hf =>
      rw [fwdL_subst0]
      exact .beta_bool_true (fwdL_sound hC)
        (by have htmp := fwdL_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_bool_false hC ht hf =>
      rw [fwdL_subst0]
      exact .beta_bool_false (fwdL_sound hC)
        (by have htmp := fwdL_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
    | .beta_nat_zero hC hz hs =>
      rw [fwdL_subst0]
      exact .beta_nat_zero (fwdL_sound hC)
        (by have htmp := fwdL_sound hz; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hs; dsimp only [fwdL] at htmp; rw [fwdL_natStepTarget] at htmp; exact htmp)
    | .beta_nat_succ hC hz hs hn =>
      rw [fwdL_subst0]
      exact .beta_nat_succ (fwdL_sound hC)
        (by have htmp := fwdL_sound hz; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_sound hs; dsimp only [fwdL] at htmp; rw [fwdL_natStepTarget] at htmp; exact htmp)
        (fwdL_sound hn)
    | .beta_eq hA hP ha hu =>
      rw [fwdL_subst0]
      exact .beta_transport (fwdL_sound hA) (fwdL_sound hP) (fwdL_sound ha)
        (by have htmp := fwdL_sound hu; rw [fwdL_subst0] at htmp; exact htmp)
    | .pi_eta hA hf =>
      dsimp only [fwdL]; rw [fwdL_shift]; exact CcttL.ConvC.pi_eta (fwdL_sound hA) (fwdL_sound hf)
    | .sigma_eta hp => exact .sigma_eta (fwdL_sound hp)
    | .rec1_eta hr => exact .rec1_eta (fwdL_sound hr)
    | .prf_irrel hp hu hv =>
      -- Discharged by the derived theorem `CcttL.el_proof_irrel` (rec1_eta + pi_eta + η_⊥)!
      exact CcttL.el_proof_irrel (fwdL_sound hp) (fwdL_sound hu) (fwdL_sound hv)
    | .empty_irrel hu hv => exact .empty_eta (fwdL_sound hu) (fwdL_sound hv)
    | .cong_pi hA hB => exact .cong_pi (fwdL_conv_sound hA) (fwdL_conv_sound hB)
    | .cong_lam hA hb => exact .cong_lam (fwdL_conv_sound hA) (fwdL_conv_sound hb)
    | .cong_app hf ha =>
      rw [fwdL_subst0]
      exact .cong_app (fwdL_conv_sound hf) (fwdL_conv_sound ha)
    | .cong_sigma hA hB => exact .cong_sigma (fwdL_conv_sound hA) (fwdL_conv_sound hB)
    | .cong_pair hA hB ha hb =>
      exact .cong_pair (fwdL_sound hA) (fwdL_sound hB) (fwdL_conv_sound ha)
        (by have htmp := fwdL_conv_sound hb; rw [fwdL_subst0] at htmp; exact htmp)
    | .cong_fst hp => exact .cong_fst (fwdL_conv_sound hp)
    | .cong_snd hp =>
      rw [fwdL_subst0]
      exact .cong_snd (fwdL_conv_sound hp)
    | .cong_rec1 hA => exact .cong_rec1 (fwdL_conv_sound hA)
    | .cong_mkRec1 ha => exact .cong_mkRec1 (fwdL_conv_sound ha)
    | .cong_proj1 hr => exact .cong_proj1 (fwdL_conv_sound hr)
    | .cong_prf hp => exact .cong_El (fwdL_conv_sound hp)
    | .cong_prfFalseElim hC hh =>
      exact .cong_elFalseElim (fwdL_conv_sound hC) (fwdL_conv_sound hh)
    | .cong_propRec hC ht hf hp =>
      rw [fwdL_subst0]
      exact .cong_omegaRec (fwdL_conv_sound hC)
        (by have htmp := fwdL_conv_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_conv_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
        (fwdL_conv_sound hp)
    | .cong_emptyRec hC he => exact .cong_emptyRec (fwdL_conv_sound hC) (fwdL_conv_sound he)
    | .cong_unitRec hC hu hx =>
      rw [fwdL_subst0]
      exact .cong_unitRec (fwdL_conv_sound hC)
        (by have htmp := fwdL_conv_sound hu; rw [fwdL_subst0] at htmp; exact htmp)
        (fwdL_conv_sound hx)
    | .cong_boolRec hC ht hf hb =>
      rw [fwdL_subst0]
      exact .cong_boolRec (fwdL_conv_sound hC)
        (by have htmp := fwdL_conv_sound ht; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_conv_sound hf; rw [fwdL_subst0] at htmp; exact htmp)
        (fwdL_conv_sound hb)
    | .cong_nsucc hn => exact .cong_nsucc (fwdL_conv_sound hn)
    | .cong_natRec hC hz hs hn =>
      rw [fwdL_subst0]
      exact .cong_natRec (fwdL_conv_sound hC)
        (by have htmp := fwdL_conv_sound hz; rw [fwdL_subst0] at htmp; exact htmp)
        (by have htmp := fwdL_conv_sound hs; dsimp only [fwdL] at htmp; rw [fwdL_natStepTarget] at htmp; exact htmp)
        (fwdL_conv_sound hn)
    | .cong_eq hA ha hb =>
      exact .cong_path (fwdL_conv_sound hA) (fwdL_conv_sound ha) (fwdL_conv_sound hb)
    | .cong_refl hA ha => exact .cong_refl (fwdL_conv_sound hA) (fwdL_conv_sound ha)
    | .cong_eqRec hA hP ha hb hq hu =>
      rw [fwdL_subst0]
      exact .cong_transport (fwdL_conv_sound hA) (fwdL_conv_sound hP)
        (fwdL_conv_sound ha) (fwdL_conv_sound hb) (fwdL_conv_sound hq)
        (by have htmp := fwdL_conv_sound hu; rw [fwdL_subst0] at htmp; exact htmp)
    | .cong_uip hSet hA ha hb hp hq =>
      exact .cong_hsetUip (fwdL_isHSetL hSet) (fwdL_conv_sound hA) (fwdL_conv_sound ha) (fwdL_conv_sound hb)
        (fwdL_conv_sound hp) (fwdL_conv_sound hq)
end

/-! ### Reverse Translation (`CcttL → CicL`) -/

def bwdL : CcttL.Term → CicL.Term
  | .var x => .var x
  | .type u => .type u
  | .omega => .prop
  | .otrue => .pTrue
  | .ofalse => .pFalse
  | .omegaRec C t f p => .propRec (bwdL C) (bwdL t) (bwdL f) (bwdL p)
  | .empty => .empty
  | .emptyRec C e => .emptyRec (bwdL C) (bwdL e)
  | .unit => .unit
  | .unitTT => .unitTT
  | .unitRec C u x => .unitRec (bwdL C) (bwdL u) (bwdL x)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec C t f b => .boolRec (bwdL C) (bwdL t) (bwdL f) (bwdL b)
  | .nat => .nat
  | .nzero => .nzero
  | .nsucc n => .nsucc (bwdL n)
  | .natRec C z s n => .natRec (bwdL C) (bwdL z) (bwdL s) (bwdL n)
  | .pi A B => .pi (bwdL A) (bwdL B)
  | .lam A b => .lam (bwdL A) (bwdL b)
  | .app f a => .app (bwdL f) (bwdL a)
  | .sigma A B => .sigma (bwdL A) (bwdL B)
  | .pair a b => .pair (bwdL a) (bwdL b)
  | .fst p => .fst (bwdL p)
  | .snd p => .snd (bwdL p)
  | .rec1 A => .rec1 (bwdL A)
  | .mkRec1 a => .mkRec1 (bwdL a)
  | .proj1 r => .proj1 (bwdL r)
  | .path A a b => .eq (bwdL A) (bwdL a) (bwdL b)
  | .refl A a => .refl (bwdL A) (bwdL a)
  | .transport A P a b q u => .eqRec (bwdL A) (bwdL P) (bwdL a) (bwdL b) (bwdL q) (bwdL u)
  | .hsetUip A a b p q => .uip (bwdL A) (bwdL a) (bwdL b) (bwdL p) (bwdL q)

def bwdCtx (Δ : CcttL.Ctx) : CicL.Ctx := Δ.map bwdL

theorem bwdL_ren (ρ : Nat → Nat) : ∀ e, bwdL (CcttL.ren ρ e) = CicL.ren ρ (bwdL e) := by
  intro e
  induction e generalizing ρ with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihC, iht, ihf, ihp]
    exact congrArg (fun X => CicL.Term.propRec X _ _ _)
      (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL C))
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihC, ihu, ihx]
    exact congrArg (fun X => CicL.Term.unitRec X _ _)
      (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL C))
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihC, iht, ihf, ihb]
    exact congrArg (fun X => CicL.Term.boolRec X _ _ _)
      (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL C))
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihC, ihz, ihs, ihn]
    exact congrArg (fun X => CicL.Term.natRec X _ _ _)
      (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL C))
  | pi A B ihA ihB =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, ihB]
    exact congrArg (CicL.Term.pi _) (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL B))
  | lam A b ihA ihb =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, ihb]
    exact congrArg (CicL.Term.lam _) (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL b))
  | app f a ihf iha => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihf, iha]
  | sigma A B ihA ihB =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, ihB]
    exact congrArg (CicL.Term.sigma _) (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL B))
  | pair a b iha ihb => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [iha, ihb]
  | fst p ihp => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihp]
  | snd p ihp => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihp]
  | rec1 A ihA => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA]
  | mkRec1 a iha => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [iha]
  | proj1 r ihr => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, ihP, iha, ihb, ihq, ihu]
    exact congrArg (fun X => CicL.Term.eqRec _ X _ _ _ _)
      (CicL.ren_ext (fun x => (liftRen_eq ρ x).symm) (bwdL P))
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [CcttL.ren, bwdL, CicL.ren]; rw [ihA, iha, ihb, ihp, ihq]

theorem bwdL_shift (e : CcttL.Term) : bwdL (CcttL.shift e) = CicL.shift (bwdL e) :=
  bwdL_ren (· + 1) e

theorem bwdL_liftSub (σ : Nat → CcttL.Term) :
    ∀ x, bwdL (CcttL.liftSub σ x) = CicL.liftSub (fun n => bwdL (σ n)) x
  | 0 => rfl
  | n + 1 => bwdL_shift (σ n)

theorem bwdL_subst (σ : Nat → CcttL.Term) :
    ∀ e, bwdL (CcttL.subst σ e) = CicL.subst (fun x => bwdL (σ x)) (bwdL e) := by
  intro e
  induction e generalizing σ with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihC, iht, ihf, ihp]
    exact congrArg (fun X => CicL.Term.propRec X _ _ _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL C))
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihC, ihu, ihx]
    exact congrArg (fun X => CicL.Term.unitRec X _ _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL C))
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihC, iht, ihf, ihb]
    exact congrArg (fun X => CicL.Term.boolRec X _ _ _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL C))
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihC, ihz, ihs, ihn]
    exact congrArg (fun X => CicL.Term.natRec X _ _ _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL C))
  | pi A B ihA ihB =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, ihB]
    exact congrArg (CicL.Term.pi _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL B))
  | lam A b ihA ihb =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, ihb]
    exact congrArg (CicL.Term.lam _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL b))
  | app f a ihf iha => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihf, iha]
  | sigma A B ihA ihB =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, ihB]
    exact congrArg (CicL.Term.sigma _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL B))
  | pair a b iha ihb => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [iha, ihb]
  | fst p ihp => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihp]
  | snd p ihp => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihp]
  | rec1 A ihA => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA]
  | mkRec1 a iha => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [iha]
  | proj1 r ihr => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, ihP, iha, ihb, ihq, ihu]
    exact congrArg (fun X => CicL.Term.eqRec _ X _ _ _ _) (CicL.subst_ext (bwdL_liftSub σ) (bwdL P))
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [CcttL.subst, bwdL, CicL.subst]; rw [ihA, iha, ihb, ihp, ihq]

theorem bwdL_subst0 (a b : CcttL.Term) :
    bwdL (CcttL.subst0 a b) = CicL.subst0 (bwdL a) (bwdL b) := by
  dsimp only [CcttL.subst0, CicL.subst0]; rw [bwdL_subst]
  apply CicL.subst_ext
  intro x
  cases x <;> rfl

theorem bwdL_natStepTarget (C : CcttL.Term) :
    bwdL (CcttL.natStepTarget C) = CicL.natStepTarget (bwdL C) := by
  dsimp only [CcttL.natStepTarget, CicL.natStepTarget]; rw [bwdL_subst]
  apply CicL.subst_ext
  intro x
  cases x <;> rfl

theorem lookup_bwdCtx {Δ : CcttL.Ctx} {x : Nat} {A : CcttL.Term}
    (h : CcttL.lookup Δ x = some A) :
    CicL.lookup (bwdCtx Δ) x = some (bwdL A) := by
  induction Δ generalizing x A with
  | nil => cases h
  | cons B Δ ih =>
    cases x with
    | zero =>
      dsimp only [CcttL.lookup] at h
      injection h with h
      subst h
      dsimp only [bwdCtx, List.map, CicL.lookup]
      exact congrArg some (bwdL_shift B).symm
    | succ n =>
      dsimp only [CcttL.lookup] at h
      cases hln : CcttL.lookup Δ n with
      | none => rw [hln] at h; cases h
      | some T =>
        rw [hln] at h
        dsimp only [Option.map] at h
        injection h with h
        subst h
        dsimp only [bwdCtx, List.map, CicL.lookup]
        rw [bwdL_shift]
        change (CicL.lookup (bwdCtx Δ) n).map CicL.shift = some (CicL.shift (bwdL T))
        rw [ih hln]
        rfl

/-! ### Theorem 1b: Reverse Soundness (`CcttL → CicL`) -/

theorem bwdL_isHSetL {A : CcttL.Term} (h : CcttL.IsHSetL A) : CicL.IsHSetL (bwdL A) := by
  induction h with
  | omega => exact .prop
  | empty => exact .empty
  | unit => exact .unit
  | bool => exact .bool
  | nat => exact .nat
  | pi _ ihB => exact .pi ihB
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | rec1 _ ihA => exact .rec1 ihA
  | path _ ihA => exact .eq ihA

mutual
  /-- **Theorem 1b (Reverse Typing Soundness):**
      Every well-typed `CcttL` derivation translates back to a well-typed `CicL` derivation. -/
  theorem bwdL_sound {Δ e B} (h : CcttL.HasTypeC Δ e B) :
      CicL.HasType (bwdCtx Δ) (bwdL e) (bwdL B) := by
    match h with
    | .var hx => exact .var (lookup_bwdCtx hx)
    | .type => exact .type
    | .omega => exact .prop
    | .otrue => exact .pTrue
    | .ofalse => exact .pFalse
    | .omegaRec hC ht hf hp =>
      rw [bwdL_subst0]
      exact .propRec (bwdL_sound hC)
        (by have htmp := bwdL_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
        (bwdL_sound hp)
    | .empty => exact .empty
    | .emptyRec hC he => exact .emptyRec (bwdL_sound hC) (bwdL_sound he)
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .unitRec hC hu hx =>
      rw [bwdL_subst0]
      exact .unitRec (bwdL_sound hC)
        (by have htmp := bwdL_sound hu; rw [bwdL_subst0] at htmp; exact htmp)
        (bwdL_sound hx)
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec hC ht hf hb =>
      rw [bwdL_subst0]
      exact .boolRec (bwdL_sound hC)
        (by have htmp := bwdL_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
        (bwdL_sound hb)
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc (bwdL_sound hn)
    | .natRec hC hz hs hn =>
      rw [bwdL_subst0]
      exact .natRec (bwdL_sound hC)
        (by have htmp := bwdL_sound hz; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hs; dsimp only [fwdL, bwdL] at htmp; rw [bwdL_natStepTarget] at htmp; exact htmp)
        (bwdL_sound hn)
    | .pi hA hB => exact .pi (bwdL_sound hA) (bwdL_sound hB)
    | .lam hA hb => exact .lam (bwdL_sound hA) (bwdL_sound hb)
    | .app hf ha =>
      rw [bwdL_subst0]
      exact .app (bwdL_sound hf) (bwdL_sound ha)
    | .sigma hA hB => exact .sigma (bwdL_sound hA) (bwdL_sound hB)
    | .pair hA hB ha hb =>
      exact .pair (bwdL_sound hA) (bwdL_sound hB) (bwdL_sound ha)
        (by have htmp := bwdL_sound hb; rw [bwdL_subst0] at htmp; exact htmp)
    | .fst hp => exact .fst (bwdL_sound hp)
    | .snd hp =>
      rw [bwdL_subst0]
      exact .snd (bwdL_sound hp)
    | .rec1 hA => exact .rec1 (bwdL_sound hA)
    | .mkRec1 ha => exact .mkRec1 (bwdL_sound ha)
    | .proj1 hr => exact .proj1 (bwdL_sound hr)
    | .path hA ha hb => exact .eq (bwdL_sound hA) (bwdL_sound ha) (bwdL_sound hb)
    | .refl hA ha => exact .refl (bwdL_sound hA) (bwdL_sound ha)
    | .transport hA hP ha hb hq hu =>
      rw [bwdL_subst0]
      exact .eqRec (bwdL_sound hA) (bwdL_sound hP) (bwdL_sound ha) (bwdL_sound hb)
        (bwdL_sound hq) (by have htmp := bwdL_sound hu; rw [bwdL_subst0] at htmp; exact htmp)
    | .hsetUip hSet hA ha hb hp hq =>
      exact .uip (bwdL_isHSetL hSet) (bwdL_sound hA) (bwdL_sound ha) (bwdL_sound hb)
        (bwdL_sound hp) (bwdL_sound hq)
    | .conv ht hAB => exact .conv (bwdL_sound ht) (bwdL_conv_sound hAB)

  /-- **Theorem 1b (Reverse Conversion Soundness):**
      Every judgmental conversion in `CcttL` translates to a judgmental conversion in `CicL`. -/
  theorem bwdL_conv_sound {Δ t u B} (h : CcttL.ConvC Δ t u B) :
      CicL.Conv (bwdCtx Δ) (bwdL t) (bwdL u) (bwdL B) := by
    match h with
    | .refl ht => exact .refl (bwdL_sound ht)
    | .symm h1 => exact .symm (bwdL_conv_sound h1)
    | .trans h1 h2 => exact .trans (bwdL_conv_sound h1) (bwdL_conv_sound h2)
    | .conv_ty h1 h2 => exact .conv_ty (bwdL_conv_sound h1) (bwdL_conv_sound h2)
    | .beta_pi hA hb ha =>
      rw [bwdL_subst0, bwdL_subst0]
      exact .beta_pi (bwdL_sound hA) (bwdL_sound hb) (bwdL_sound ha)
    | .beta_fst hA hB ha hb =>
      exact .beta_fst (bwdL_sound hA) (bwdL_sound hB) (bwdL_sound ha)
        (by have htmp := bwdL_sound hb; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_snd hA hB ha hb =>
      rw [bwdL_subst0]
      exact .beta_snd (bwdL_sound hA) (bwdL_sound hB) (bwdL_sound ha)
        (by have htmp := bwdL_sound hb; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_proj1 ha => exact .beta_proj1 (bwdL_sound ha)
    | .beta_omega_true hC ht hf =>
      rw [bwdL_subst0]
      exact .beta_prop_true (bwdL_sound hC)
        (by have htmp := bwdL_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_omega_false hC ht hf =>
      rw [bwdL_subst0]
      exact .beta_prop_false (bwdL_sound hC)
        (by have htmp := bwdL_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_unit hC hu =>
      rw [bwdL_subst0]
      exact .beta_unit (bwdL_sound hC)
        (by have htmp := bwdL_sound hu; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_bool_true hC ht hf =>
      rw [bwdL_subst0]
      exact .beta_bool_true (bwdL_sound hC)
        (by have htmp := bwdL_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_bool_false hC ht hf =>
      rw [bwdL_subst0]
      exact .beta_bool_false (bwdL_sound hC)
        (by have htmp := bwdL_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
    | .beta_nat_zero hC hz hs =>
      rw [bwdL_subst0]
      exact .beta_nat_zero (bwdL_sound hC)
        (by have htmp := bwdL_sound hz; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hs; dsimp only [fwdL, bwdL] at htmp; rw [bwdL_natStepTarget] at htmp; exact htmp)
    | .beta_nat_succ hC hz hs hn =>
      rw [bwdL_subst0]
      exact .beta_nat_succ (bwdL_sound hC)
        (by have htmp := bwdL_sound hz; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_sound hs; dsimp only [fwdL, bwdL] at htmp; rw [bwdL_natStepTarget] at htmp; exact htmp)
        (bwdL_sound hn)
    | .beta_transport hA hP ha hu =>
      rw [bwdL_subst0]
      exact .beta_eq (bwdL_sound hA) (bwdL_sound hP) (bwdL_sound ha)
        (by have htmp := bwdL_sound hu; rw [bwdL_subst0] at htmp; exact htmp)
    | .pi_eta hA hf =>
      dsimp only [bwdL]; rw [bwdL_shift]; exact CicL.Conv.pi_eta (bwdL_sound hA) (bwdL_sound hf)
    | .sigma_eta hp => exact .sigma_eta (bwdL_sound hp)
    | .rec1_eta hr => exact .rec1_eta (bwdL_sound hr)
    | .empty_eta hu hv => exact .empty_irrel (bwdL_sound hu) (bwdL_sound hv)
    | .cong_pi hA hB => exact .cong_pi (bwdL_conv_sound hA) (bwdL_conv_sound hB)
    | .cong_lam hA hb => exact .cong_lam (bwdL_conv_sound hA) (bwdL_conv_sound hb)
    | .cong_app hf ha =>
      rw [bwdL_subst0]
      exact .cong_app (bwdL_conv_sound hf) (bwdL_conv_sound ha)
    | .cong_sigma hA hB => exact .cong_sigma (bwdL_conv_sound hA) (bwdL_conv_sound hB)
    | .cong_pair hA hB ha hb =>
      exact .cong_pair (bwdL_sound hA) (bwdL_sound hB) (bwdL_conv_sound ha)
        (by have htmp := bwdL_conv_sound hb; rw [bwdL_subst0] at htmp; exact htmp)
    | .cong_fst hp => exact .cong_fst (bwdL_conv_sound hp)
    | .cong_snd hp =>
      rw [bwdL_subst0]
      exact .cong_snd (bwdL_conv_sound hp)
    | .cong_rec1 hA => exact .cong_rec1 (bwdL_conv_sound hA)
    | .cong_mkRec1 ha => exact .cong_mkRec1 (bwdL_conv_sound ha)
    | .cong_proj1 hr => exact .cong_proj1 (bwdL_conv_sound hr)
    | .cong_omegaRec hC ht hf hp =>
      rw [bwdL_subst0]
      exact .cong_propRec (bwdL_conv_sound hC)
        (by have htmp := bwdL_conv_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_conv_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
        (bwdL_conv_sound hp)
    | .cong_emptyRec hC he => exact .cong_emptyRec (bwdL_conv_sound hC) (bwdL_conv_sound he)
    | .cong_unitRec hC hu hx =>
      rw [bwdL_subst0]
      exact .cong_unitRec (bwdL_conv_sound hC)
        (by have htmp := bwdL_conv_sound hu; rw [bwdL_subst0] at htmp; exact htmp)
        (bwdL_conv_sound hx)
    | .cong_boolRec hC ht hf hb =>
      rw [bwdL_subst0]
      exact .cong_boolRec (bwdL_conv_sound hC)
        (by have htmp := bwdL_conv_sound ht; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_conv_sound hf; rw [bwdL_subst0] at htmp; exact htmp)
        (bwdL_conv_sound hb)
    | .cong_nsucc hn => exact .cong_nsucc (bwdL_conv_sound hn)
    | .cong_natRec hC hz hs hn =>
      rw [bwdL_subst0]
      exact .cong_natRec (bwdL_conv_sound hC)
        (by have htmp := bwdL_conv_sound hz; rw [bwdL_subst0] at htmp; exact htmp)
        (by have htmp := bwdL_conv_sound hs; dsimp only [fwdL, bwdL] at htmp; rw [bwdL_natStepTarget] at htmp; exact htmp)
        (bwdL_conv_sound hn)
    | .cong_path hA ha hb =>
      exact .cong_eq (bwdL_conv_sound hA) (bwdL_conv_sound ha) (bwdL_conv_sound hb)
    | .cong_refl hA ha => exact .cong_refl (bwdL_conv_sound hA) (bwdL_conv_sound ha)
    | .cong_transport hA hP ha hb hq hu =>
      rw [bwdL_subst0]
      exact .cong_eqRec (bwdL_conv_sound hA) (bwdL_conv_sound hP)
        (bwdL_conv_sound ha) (bwdL_conv_sound hb) (bwdL_conv_sound hq)
        (by have htmp := bwdL_conv_sound hu; rw [bwdL_subst0] at htmp; exact htmp)
    | .cong_hsetUip hSet hA ha hb hp hq =>
      exact .cong_uip (bwdL_isHSetL hSet) (bwdL_conv_sound hA) (bwdL_conv_sound ha) (bwdL_conv_sound hb)
        (bwdL_conv_sound hp) (bwdL_conv_sound hq)
end

/-! ### Roundtrip Identities & Theorem 1c (Bidirectional Logical Conservativity) -/

/-- Exact syntactic roundtrip on all `CcttL` terms: `fwdL (bwdL e) = e`. -/
theorem fwdL_bwdL : ∀ e : CcttL.Term, fwdL (bwdL e) = e := by
  intro e
  induction e with
  | var x => rfl
  | type u => rfl
  | omega => rfl
  | otrue => rfl
  | ofalse => rfl
  | omegaRec C t f p ihC iht ihf ihp => dsimp only [bwdL, fwdL]; rw [ihC, iht, ihf, ihp]
  | empty => rfl
  | emptyRec C e ihC ihe => dsimp only [bwdL, fwdL]; rw [ihC, ihe]
  | unit => rfl
  | unitTT => rfl
  | unitRec C u x ihC ihu ihx => dsimp only [bwdL, fwdL]; rw [ihC, ihu, ihx]
  | bool => rfl
  | btrue => rfl
  | bfalse => rfl
  | boolRec C t f b ihC iht ihf ihb => dsimp only [bwdL, fwdL]; rw [ihC, iht, ihf, ihb]
  | nat => rfl
  | nzero => rfl
  | nsucc n ihn => dsimp only [bwdL, fwdL]; rw [ihn]
  | natRec C z s n ihC ihz ihs ihn => dsimp only [bwdL, fwdL]; rw [ihC, ihz, ihs, ihn]
  | pi A B ihA ihB => dsimp only [bwdL, fwdL]; rw [ihA, ihB]
  | lam A b ihA ihb => dsimp only [bwdL, fwdL]; rw [ihA, ihb]
  | app f a ihf iha => dsimp only [bwdL, fwdL]; rw [ihf, iha]
  | sigma A B ihA ihB => dsimp only [bwdL, fwdL]; rw [ihA, ihB]
  | pair a b iha ihb => dsimp only [bwdL, fwdL]; rw [iha, ihb]
  | fst p ihp => dsimp only [bwdL, fwdL]; rw [ihp]
  | snd p ihp => dsimp only [bwdL, fwdL]; rw [ihp]
  | rec1 A ihA => dsimp only [bwdL, fwdL]; rw [ihA]
  | mkRec1 a iha => dsimp only [bwdL, fwdL]; rw [iha]
  | proj1 r ihr => dsimp only [bwdL, fwdL]; rw [ihr]
  | path A a b ihA iha ihb => dsimp only [bwdL, fwdL]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [bwdL, fwdL]; rw [ihA, iha]
  | transport A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [bwdL, fwdL]; rw [ihA, ihP, iha, ihb, ihq, ihu]
  | hsetUip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [bwdL, fwdL]; rw [ihA, iha, ihb, ihp, ihq]

/-- `IsPure t` holds when a `CicL` term does not use the `prf`/`prfTrue`/`prfFalseElim`
    constructors (i.e. pure data, sorts, `Prop` boolean expressions, `Eq`, `Π`, `Σ`, `rec1`). -/
inductive IsPure : CicL.Term → Prop
  | var (x : Nat) : IsPure (.var x)
  | type (u : Nat) : IsPure (.type u)
  | prop : IsPure .prop
  | pTrue : IsPure .pTrue
  | pFalse : IsPure .pFalse
  | propRec {C t f p} : IsPure C → IsPure t → IsPure f → IsPure p → IsPure (.propRec C t f p)
  | empty : IsPure .empty
  | emptyRec {C e} : IsPure C → IsPure e → IsPure (.emptyRec C e)
  | unit : IsPure .unit
  | unitTT : IsPure .unitTT
  | unitRec {C u x} : IsPure C → IsPure u → IsPure x → IsPure (.unitRec C u x)
  | bool : IsPure .bool
  | btrue : IsPure .btrue
  | bfalse : IsPure .bfalse
  | boolRec {C t f b} : IsPure C → IsPure t → IsPure f → IsPure b → IsPure (.boolRec C t f b)
  | nat : IsPure .nat
  | nzero : IsPure .nzero
  | nsucc {n} : IsPure n → IsPure (.nsucc n)
  | natRec {C z s n} : IsPure C → IsPure z → IsPure s → IsPure n → IsPure (.natRec C z s n)
  | pi {A B} : IsPure A → IsPure B → IsPure (.pi A B)
  | lam {A b} : IsPure A → IsPure b → IsPure (.lam A b)
  | app {f a} : IsPure f → IsPure a → IsPure (.app f a)
  | sigma {A B} : IsPure A → IsPure B → IsPure (.sigma A B)
  | pair {a b} : IsPure a → IsPure b → IsPure (.pair a b)
  | fst {p} : IsPure p → IsPure (.fst p)
  | snd {p} : IsPure p → IsPure (.snd p)
  | rec1 {A} : IsPure A → IsPure (.rec1 A)
  | mkRec1 {a} : IsPure a → IsPure (.mkRec1 a)
  | proj1 {r} : IsPure r → IsPure (.proj1 r)
  | eq {A a b} : IsPure A → IsPure a → IsPure b → IsPure (.eq A a b)
  | refl {A a} : IsPure A → IsPure a → IsPure (.refl A a)
  | eqRec {A P a b q u} :
      IsPure A → IsPure P → IsPure a → IsPure b → IsPure q → IsPure u →
      IsPure (.eqRec A P a b q u)
  | uip {A a b p q} :
      IsPure A → IsPure a → IsPure b → IsPure p → IsPure q → IsPure (.uip A a b p q)

theorem bwdL_fwdL_pure {t : CicL.Term} (h : IsPure t) : bwdL (fwdL t) = t := by
  induction h with
  | var _ | type _ | prop | pTrue | pFalse | empty | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | propRec _ _ _ _ ihC iht ihf ihp => dsimp only [fwdL, bwdL]; rw [ihC, iht, ihf, ihp]
  | emptyRec _ _ ihC ihe => dsimp only [fwdL, bwdL]; rw [ihC, ihe]
  | unitRec _ _ _ ihC ihu ihx => dsimp only [fwdL, bwdL]; rw [ihC, ihu, ihx]
  | boolRec _ _ _ _ ihC iht ihf ihb => dsimp only [fwdL, bwdL]; rw [ihC, iht, ihf, ihb]
  | nsucc _ ihn => dsimp only [fwdL, bwdL]; rw [ihn]
  | natRec _ _ _ _ ihC ihz ihs ihn => dsimp only [fwdL, bwdL]; rw [ihC, ihz, ihs, ihn]
  | pi _ _ ihA ihB => dsimp only [fwdL, bwdL]; rw [ihA, ihB]
  | lam _ _ ihA ihb => dsimp only [fwdL, bwdL]; rw [ihA, ihb]
  | app _ _ ihf iha => dsimp only [fwdL, bwdL]; rw [ihf, iha]
  | sigma _ _ ihA ihB => dsimp only [fwdL, bwdL]; rw [ihA, ihB]
  | pair _ _ iha ihb => dsimp only [fwdL, bwdL]; rw [iha, ihb]
  | fst _ ihp => dsimp only [fwdL, bwdL]; rw [ihp]
  | snd _ ihp => dsimp only [fwdL, bwdL]; rw [ihp]
  | rec1 _ ihA => dsimp only [fwdL, bwdL]; rw [ihA]
  | mkRec1 _ iha => dsimp only [fwdL, bwdL]; rw [iha]
  | proj1 _ ihr => dsimp only [fwdL, bwdL]; rw [ihr]
  | eq _ _ _ ihA iha ihb => dsimp only [fwdL, bwdL]; rw [ihA, iha, ihb]
  | refl _ _ ihA iha => dsimp only [fwdL, bwdL]; rw [ihA, iha]
  | eqRec _ _ _ _ _ _ ihA ihP iha ihb ihq ihu =>
    dsimp only [fwdL, bwdL]; rw [ihA, ihP, iha, ihb, ihq, ihu]
  | uip _ _ _ _ _ ihA iha ihb ihp ihq =>
    dsimp only [fwdL, bwdL]; rw [ihA, iha, ihb, ihp, ihq]

/-- Image of `CcttL.El` inside `CicL`: `cicEl p := rec1 (pi (eq prop p pFalse) empty)`. -/
def cicEl (p : CicL.Term) : CicL.Term :=
  .rec1 (.pi (.eq .prop p .pFalse) .empty)

theorem bwdL_fwdL_prf (p : CicL.Term) :
    bwdL (fwdL (.prf p)) = cicEl (bwdL (fwdL p)) := rfl

/-- Constructive coercion in `CicL` from `cicEl p` back to `prf p` (via `propRec`). -/
def cicElToPrf (p e : CicL.Term) : CicL.Term :=
  let motive : CicL.Term := .pi (cicEl (.var 0)) (.prf (.var 1))
  let tBranch : CicL.Term := .lam (cicEl .pTrue) .prfTrue
  let fBranch : CicL.Term :=
    .lam (cicEl .pFalse) (.emptyRec (.prf .pFalse) (.app (.proj1 (.var 0)) (.refl .prop .pFalse)))
  .app (.propRec motive tBranch fBranch p) e

theorem HasType_cicElToPrf {Γ p e}
    (hp : CicL.HasType Γ p .prop)
    (he : CicL.HasType Γ e (cicEl p)) :
    CicL.HasType Γ (cicElToPrf p e) (.prf p) := by
  let motive : CicL.Term := .pi (cicEl (.var 0)) (.prf (.var 1))
  have hMot : CicL.HasType (.prop :: Γ) motive (.type 0) := by
    have hDom : CicL.HasType (.prop :: Γ) (cicEl (.var 0)) (.type 0) :=
      .rec1 (.pi (.eq .prop (.var rfl) .pFalse) .empty)
    have hVar1 : CicL.HasType (cicEl (.var 0) :: .prop :: Γ) (.var 1) .prop :=
      .var rfl
    exact .pi hDom (.prf hVar1)
  have hT : CicL.HasType Γ (.lam (cicEl .pTrue) .prfTrue) (CicL.subst0 .pTrue motive) := by
    change CicL.HasType Γ (.lam (cicEl .pTrue) .prfTrue) (.pi (cicEl .pTrue) (.prf .pTrue))
    exact .lam (.rec1 (.pi (.eq .prop .pTrue .pFalse) .empty)) .prfTrue
  have hF : CicL.HasType Γ
      (.lam (cicEl .pFalse) (.emptyRec (.prf .pFalse) (.app (.proj1 (.var 0)) (.refl .prop .pFalse))))
      (CicL.subst0 .pFalse motive) := by
    change CicL.HasType Γ _ (.pi (cicEl .pFalse) (.prf .pFalse))
    refine .lam (.rec1 (.pi (.eq .prop .pFalse .pFalse) .empty)) ?_
    have hv0 : CicL.HasType (cicEl .pFalse :: Γ) (.var 0) (cicEl .pFalse) := .var rfl
    exact .emptyRec (.prf .pFalse) (.app (.proj1 hv0) (.refl .prop .pFalse))
  have hRec : CicL.HasType Γ (.propRec motive _ _ p) (CicL.subst0 p motive) :=
    .propRec hMot hT hF hp
  have hSub : CicL.subst0 p motive = .pi (cicEl p) (.prf (CicL.shift p)) := by
    dsimp only [motive, cicEl, CicL.subst0, CicL.subst, CicL.sub0, CicL.liftSub, CicL.shift]
  rw [hSub] at hRec
  have hApp : CicL.HasType Γ (cicElToPrf p e) (CicL.subst0 e (.prf (CicL.shift p))) :=
    .app hRec he
  have hEnd : CicL.subst0 e (.prf (CicL.shift p)) = .prf p := by
    dsimp only [CicL.subst0, CicL.subst]
    exact congrArg CicL.Term.prf (CicL.subst0_shift e p)
  exact hEnd ▸ hApp

/-- Constructive coercion in `CicL` from `prf p` to `cicEl p`. -/
def cicPrfToEl (p h : CicL.Term) : CicL.Term :=
  .mkRec1 (.lam (.eq .prop p .pFalse)
    (.prfFalseElim .empty
      (.eqRec .prop (.prf (.var 0)) (CicL.shift p) .pFalse (.var 0) (CicL.shift h))))

theorem HasType_cicPrfToEl {Γ p h}
    (hp : CicL.HasType Γ p .prop)
    (hh : CicL.HasType Γ h (.prf p)) :
    CicL.HasType Γ (cicPrfToEl p h) (cicEl p) := by
  have hEq : CicL.HasType Γ (.eq .prop p .pFalse) (.type 0) :=
    .eq .prop hp .pFalse
  have hP : CicL.HasType (.prop :: .eq .prop p .pFalse :: Γ) (.prf (.var 0)) (.type 0) :=
    .prf (.var rfl)
  have htr : CicL.HasType (.eq .prop p .pFalse :: Γ)
      (.eqRec .prop (.prf (.var 0)) (CicL.shift p) .pFalse (.var 0) (CicL.shift h))
      (.prf .pFalse) :=
    .eqRec .prop hP hp.weaken .pFalse (.var rfl) hh.weaken
  exact .mkRec1 (.lam hEq (.prfFalseElim .empty htr))

/-- Every type in a context `Γ` is `IsPure`. -/
def PureCtx (Γ : CicL.Ctx) : Prop := ∀ A, A ∈ Γ → IsPure A

theorem bwdCtx_fwdCtx_pure {Γ : CicL.Ctx} (hΓ : PureCtx Γ) :
    bwdCtx (fwdCtx Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    have hA : IsPure A := hΓ A (List.Mem.head Γ)
    have htl : PureCtx Γ := fun B hB => hΓ B (List.Mem.tail A hB)
    change bwdL (fwdL A) :: bwdCtx (fwdCtx Γ) = A :: Γ
    rw [bwdL_fwdL_pure hA, ih htl]

/-- Syntactic class of Stratum L propositions in `CicL`:
    closed under pure types (including `Eq`, `Empty`, `Unit`, algebraic predicates),
    strict propositions `prf p`, dependent universal quantification over pure types,
    propositional implication, dependent existentials over pure types, conjunction,
    and 1-field η-records. -/
inductive LProp : CicL.Ctx → CicL.Term → Prop
  | pure {Γ A u} :
      IsPure A →
      CicL.HasType Γ A (.type u) →
      LProp Γ A
  | prf {Γ p} :
      IsPure p →
      CicL.HasType Γ p .prop →
      LProp Γ (.prf p)
  | forallPure {Γ A B u} :
      IsPure A →
      CicL.HasType Γ A (.type u) →
      LProp (A :: Γ) B →
      LProp Γ (.pi A B)
  | imp {Γ P Q} :
      LProp Γ P →
      LProp Γ Q →
      LProp Γ (.pi P (CicL.shift Q))
  | existsPure {Γ A B u} :
      IsPure A →
      CicL.HasType Γ A (.type u) →
      LProp (A :: Γ) B →
      LProp Γ (.sigma A B)
  | conj {Γ P Q} :
      LProp Γ P →
      LProp Γ Q →
      LProp Γ (.sigma P (CicL.shift Q))
  | rec1 {Γ P} :
      LProp Γ P →
      LProp Γ (.rec1 P)

/-- In-calculus logical equivalence between `A` and `B` in `CicL`,
    witnessed by explicit well-typed functions in both directions. -/
def TypeEquiv (Γ : CicL.Ctx) (A B : CicL.Term) : Prop :=
  ∃ u f g,
    CicL.HasType Γ A (.type u) ∧
    CicL.HasType Γ B (.type u) ∧
    CicL.HasType Γ f (.pi A (CicL.shift B)) ∧
    CicL.HasType Γ g (.pi B (CicL.shift A))

private theorem renOk_insert (Γ : CicL.Ctx) (A X : CicL.Term) :
    CicL.RenOk (CicL.liftRen (· + 1)) (A :: Γ) (CicL.shift A :: X :: Γ) := by
  intro x T hx
  cases x with
  | zero =>
    dsimp only [CicL.lookup, CicL.liftRen] at hx ⊢
    injection hx with hx
    subst hx
    apply congrArg some
    dsimp only [CicL.shift]; rw [CicL.ren_comp, CicL.ren_comp]
    exact CicL.ren_ext (fun _ => rfl) A
  | succ n =>
    dsimp only [CicL.lookup, CicL.liftRen] at hx ⊢
    cases hln : CicL.lookup Γ n with
    | none => rw [hln] at hx; cases hx
    | some B =>
      rw [hln] at hx
      dsimp only [Option.map] at hx
      injection hx with hx
      subst hx
      dsimp only [Option.map]
      apply congrArg some
      dsimp only [CicL.shift]; rw [CicL.ren_comp, CicL.ren_comp]
      exact CicL.ren_ext (fun _ => rfl) B

private theorem ren_lift_shift_comm (t : CicL.Term) :
    CicL.ren (CicL.liftRen (· + 1)) (CicL.shift t) = CicL.shift (CicL.shift t) := by
  dsimp only [CicL.shift]; rw [CicL.ren_comp, CicL.ren_comp]
  exact CicL.ren_ext (fun _ => rfl) t

private theorem subst0_var0_ren_lift (t : CicL.Term) :
    CicL.subst0 (.var 0) (CicL.ren (CicL.liftRen (· + 1)) t) = t := by
  dsimp only [CicL.subst0]; rw [CicL.subst_ren]
  have h1 : CicL.subst (fun x => CicL.sub0 (.var 0) (CicL.liftRen (· + 1) x)) t =
      CicL.subst CicL.Term.var t := by
    apply CicL.subst_ext
    intro x
    cases x <;> rfl
  rw [h1, CicL.subst_id]

private theorem shift_pi_shift (A B : CicL.Term) :
    CicL.shift (.pi A (CicL.shift B)) = .pi (CicL.shift A) (CicL.shift (CicL.shift B)) := by
  dsimp only [CicL.shift, CicL.ren]; rw [CicL.ren_comp, CicL.ren_comp]
  exact congrArg (CicL.Term.pi _) (CicL.ren_ext (fun _ => rfl) B)

private theorem shift_sigma_shift (A B : CicL.Term) :
    CicL.shift (.sigma A (CicL.shift B)) = .sigma (CicL.shift A) (CicL.shift (CicL.shift B)) := by
  dsimp only [CicL.shift, CicL.ren]; rw [CicL.ren_comp, CicL.ren_comp]
  exact congrArg (CicL.Term.sigma _) (CicL.ren_ext (fun _ => rfl) B)

private theorem subst0_ren_lift_shift (a t : CicL.Term) :
    CicL.subst0 a (CicL.ren (CicL.liftRen (· + 1)) (CicL.shift t)) = CicL.shift t := by
  rw [ren_lift_shift_comm, CicL.subst0_shift]

private theorem shift_ren_shift (t : CicL.Term) :
    CicL.ren (CicL.liftRen (· + 1)) t = CicL.ren (CicL.liftRen (· + 1)) t := rfl

private theorem subst0_app_shift {Γ f a A B}
    (hf : CicL.HasType Γ f (.pi A (CicL.shift B)))
    (ha : CicL.HasType Γ a A) :
    CicL.HasType Γ (.app f a) B := by
  have h := CicL.HasType.app hf ha
  rw [CicL.subst0_shift] at h
  exact h

/-- **Key Roundtrip Lemma:** Every Stratum L proposition `φ` in a pure context is
    explicitly logically equivalent inside `CicL` to its roundtrip `bwdL (fwdL φ)`. -/
theorem LProp.typeEquiv {Γ φ} (hΓ : PureCtx Γ) (h : LProp Γ φ) :
    TypeEquiv Γ φ (bwdL (fwdL φ)) := by
  induction h with
  | pure hPure hA =>
    rw [bwdL_fwdL_pure hPure]
    exact ⟨_, .lam _ (.var 0), .lam _ (.var 0), hA, hA,
      .lam hA (.var rfl), .lam hA (.var rfl)⟩
  | prf hPure hp =>
    rw [bwdL_fwdL_prf, bwdL_fwdL_pure hPure]
    have hPrf : CicL.HasType _ (.prf _) (.type 0) := .prf hp
    have hEl : CicL.HasType _ (cicEl _) (.type 0) :=
      .rec1 (.pi (.eq .prop hp .pFalse) .empty)
    have hTo : CicL.HasType _ (.lam (.prf _) (cicPrfToEl (CicL.shift _) (.var 0)))
        (.pi (.prf _) (CicL.shift (cicEl _))) :=
      .lam hPrf (HasType_cicPrfToEl hp.weaken (.var rfl))
    have hFrom : CicL.HasType _ (.lam (cicEl _) (cicElToPrf (CicL.shift _) (.var 0)))
        (.pi (cicEl _) (CicL.shift (.prf _))) :=
      .lam hEl (HasType_cicElToPrf hp.weaken (.var rfl))
    exact ⟨0, _, _, hPrf, hEl, hTo, hFrom⟩
  | @forallPure Γ A B u hPureA hA hB ih =>
    have hΓ' : PureCtx (A :: Γ) := by
      intro X hX
      cases hX with
      | head => exact hPureA
      | tail _ hmem => exact hΓ X hmem
    rcases ih hΓ' with ⟨v, fB, gB, hBty, hB'ty, hfB, hgB⟩
    have hAeq : bwdL (fwdL A) = A := bwdL_fwdL_pure hPureA
    dsimp only [fwdL, bwdL]; rw [hAeq]
    have hPi1 : CicL.HasType Γ (.pi A B) (.type (max u v)) := .pi hA hBty
    have hPi2 : CicL.HasType Γ (.pi A (bwdL (fwdL B))) (.type (max u v)) := .pi hA hB'ty
    -- Forward: `λ (k : Π A B). λ (x : A). fB[x] (k x)`
    let kDom := CicL.Term.pi A B
    let kDom' := CicL.Term.pi A (bwdL (fwdL B))
    have hTo : CicL.HasType Γ
        (.lam kDom (.lam (CicL.shift A)
          (.app (CicL.ren (CicL.liftRen (· + 1)) fB) (.app (.var 1) (.var 0)))))
        (.pi kDom (CicL.shift kDom')) := by
      refine .lam hPi1 (.lam hA.weaken ?_)
      have hfB' := hfB.ren (renOk_insert Γ A kDom)
      have hvar1 : CicL.HasType (CicL.shift A :: kDom :: Γ) (.var 1) (CicL.shift (CicL.shift kDom)) :=
        .var rfl
      have hvar0 : CicL.HasType (CicL.shift A :: kDom :: Γ) (.var 0) (CicL.shift (CicL.shift A)) :=
        .var rfl
      -- Type of `var 1` is `pi (shift (shift A)) (ren (liftRen (·+1)) (ren (liftRen (·+1)) B))`
      have hpi1eq : CicL.shift (CicL.shift kDom) =
          .pi (CicL.shift (CicL.shift A))
              (CicL.ren (CicL.liftRen (· + 1)) (CicL.ren (CicL.liftRen (· + 1)) B)) := rfl
      rw [hpi1eq] at hvar1
      have happ1 := CicL.HasType.app hvar1 hvar0
      rw [subst0_var0_ren_lift] at happ1
      -- `hfB'` has type `pi (ren (liftRen (·+1)) B) (ren (liftRen (·+1)) (ren (liftRen (·+1)) (bwdL (fwdL B))))`
      have hfBeq : CicL.ren (CicL.liftRen (· + 1)) (.pi B (CicL.shift (bwdL (fwdL B)))) =
          .pi (CicL.ren (CicL.liftRen (· + 1)) B)
              (CicL.shift (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B)))) := by
        dsimp only [CicL.ren, CicL.shift]; rw [CicL.ren_comp, CicL.ren_comp]
        apply congrArg (CicL.Term.pi _)
        exact CicL.ren_ext (fun x => by cases x <;> rfl) (bwdL (fwdL B))
      rw [hfBeq] at hfB'
      exact subst0_app_shift hfB' happ1
    have hFrom : CicL.HasType Γ
        (.lam kDom' (.lam (CicL.shift A)
          (.app (CicL.ren (CicL.liftRen (· + 1)) gB) (.app (.var 1) (.var 0)))))
        (.pi kDom' (CicL.shift kDom)) := by
      refine .lam hPi2 (.lam hA.weaken ?_)
      have hgB' := hgB.ren (renOk_insert Γ A kDom')
      have hvar1 : CicL.HasType (CicL.shift A :: kDom' :: Γ) (.var 1) (CicL.shift (CicL.shift kDom')) :=
        .var rfl
      have hvar0 : CicL.HasType (CicL.shift A :: kDom' :: Γ) (.var 0) (CicL.shift (CicL.shift A)) :=
        .var rfl
      have hpi2eq : CicL.shift (CicL.shift kDom') =
          .pi (CicL.shift (CicL.shift A))
              (CicL.ren (CicL.liftRen (· + 1)) (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B)))) := rfl
      rw [hpi2eq] at hvar1
      have happ1 := CicL.HasType.app hvar1 hvar0
      rw [subst0_var0_ren_lift] at happ1
      have hgBeq : CicL.ren (CicL.liftRen (· + 1)) (.pi (bwdL (fwdL B)) (CicL.shift B)) =
          .pi (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B)))
              (CicL.shift (CicL.ren (CicL.liftRen (· + 1)) B)) := by
        dsimp only [CicL.ren, CicL.shift]; rw [CicL.ren_comp, CicL.ren_comp]
        apply congrArg (CicL.Term.pi _)
        exact CicL.ren_ext (fun x => by cases x <;> rfl) B
      rw [hgBeq] at hgB'
      exact subst0_app_shift hgB' happ1
    exact ⟨max u v, _, _, hPi1, hPi2, hTo, hFrom⟩
  | @imp Γ P Q hP hQ ihP ihQ =>
    rcases ihP hΓ with ⟨u, fP, gP, hPty, hP'ty, hfP, hgP⟩
    rcases ihQ hΓ with ⟨v, fQ, gQ, hQty, hQ'ty, hfQ, hgQ⟩
    let P' := bwdL (fwdL P)
    let Q' := bwdL (fwdL Q)
    have hshiftQ : bwdL (fwdL (CicL.shift Q)) = CicL.shift Q' := by
      rw [fwdL_shift, bwdL_shift]
    dsimp only [fwdL, bwdL]; rw [hshiftQ]
    have hImp1 : CicL.HasType Γ (.pi P (CicL.shift Q)) (.type (max u v)) :=
      .pi hPty hQty.weaken
    have hImp2 : CicL.HasType Γ (.pi P' (CicL.shift Q')) (.type (max u v)) :=
      .pi hP'ty hQ'ty.weaken
    let k1 := CicL.Term.pi P (CicL.shift Q)
    let k2 := CicL.Term.pi P' (CicL.shift Q')
    have hTo : CicL.HasType Γ
        (.lam k1 (.lam (CicL.shift P')
          (.app (CicL.shift (CicL.shift fQ))
            (.app (.var 1) (.app (CicL.shift (CicL.shift gP)) (.var 0))))))
        (.pi k1 (CicL.shift k2)) := by
      refine .lam hImp1 (.lam hP'ty.weaken ?_)
      have hgP2 := hgP.weaken (B := k1) |>.weaken (B := CicL.shift P')
      have hfQ2 := hfQ.weaken (B := k1) |>.weaken (B := CicL.shift P')
      have hvar0 : CicL.HasType (CicL.shift P' :: k1 :: Γ) (.var 0) (CicL.shift (CicL.shift P')) :=
        .var rfl
      have hvar1 : CicL.HasType (CicL.shift P' :: k1 :: Γ) (.var 1) (CicL.shift (CicL.shift k1)) :=
        .var rfl
      have hgP2' : CicL.HasType (CicL.shift P' :: k1 :: Γ)
          (CicL.shift (CicL.shift gP))
          (.pi (CicL.shift (CicL.shift P')) (CicL.shift (CicL.shift (CicL.shift P)))) := by
        rw [shift_pi_shift, shift_pi_shift] at hgP2
        exact hgP2
      have harg : CicL.HasType (CicL.shift P' :: k1 :: Γ)
          (.app (CicL.shift (CicL.shift gP)) (.var 0))
          (CicL.shift (CicL.shift P)) := subst0_app_shift hgP2' hvar0
      have hk1eq : CicL.shift (CicL.shift k1) =
          .pi (CicL.shift (CicL.shift P)) (CicL.shift (CicL.shift (CicL.shift Q))) := by
        change CicL.shift (CicL.shift (.pi P (CicL.shift Q))) = _
        rw [shift_pi_shift, shift_pi_shift]
      rw [hk1eq] at hvar1
      have hmid : CicL.HasType (CicL.shift P' :: k1 :: Γ)
          (.app (.var 1) (.app (CicL.shift (CicL.shift gP)) (.var 0)))
          (CicL.shift (CicL.shift Q)) := subst0_app_shift hvar1 harg
      have hfQ2' : CicL.HasType (CicL.shift P' :: k1 :: Γ)
          (CicL.shift (CicL.shift fQ))
          (.pi (CicL.shift (CicL.shift Q)) (CicL.shift (CicL.shift (CicL.shift Q')))) := by
        rw [shift_pi_shift, shift_pi_shift] at hfQ2
        exact hfQ2
      have hres := subst0_app_shift hfQ2' hmid
      have hgoal : CicL.shift (CicL.shift Q') =
          CicL.ren (CicL.liftRen (· + 1)) (CicL.shift Q') := (ren_lift_shift_comm Q').symm
      rw [hgoal] at hres
      exact hres
    have hFrom : CicL.HasType Γ
        (.lam k2 (.lam (CicL.shift P)
          (.app (CicL.shift (CicL.shift gQ))
            (.app (.var 1) (.app (CicL.shift (CicL.shift fP)) (.var 0))))))
        (.pi k2 (CicL.shift k1)) := by
      refine .lam hImp2 (.lam hPty.weaken ?_)
      have hfP2 := hfP.weaken (B := k2) |>.weaken (B := CicL.shift P)
      have hgQ2 := hgQ.weaken (B := k2) |>.weaken (B := CicL.shift P)
      have hvar0 : CicL.HasType (CicL.shift P :: k2 :: Γ) (.var 0) (CicL.shift (CicL.shift P)) :=
        .var rfl
      have hvar1 : CicL.HasType (CicL.shift P :: k2 :: Γ) (.var 1) (CicL.shift (CicL.shift k2)) :=
        .var rfl
      have hfP2' : CicL.HasType (CicL.shift P :: k2 :: Γ)
          (CicL.shift (CicL.shift fP))
          (.pi (CicL.shift (CicL.shift P)) (CicL.shift (CicL.shift (CicL.shift P')))) := by
        rw [shift_pi_shift, shift_pi_shift] at hfP2
        exact hfP2
      have harg : CicL.HasType (CicL.shift P :: k2 :: Γ)
          (.app (CicL.shift (CicL.shift fP)) (.var 0))
          (CicL.shift (CicL.shift P')) := subst0_app_shift hfP2' hvar0
      have hk2eq : CicL.shift (CicL.shift k2) =
          .pi (CicL.shift (CicL.shift P')) (CicL.shift (CicL.shift (CicL.shift Q'))) := by
        change CicL.shift (CicL.shift (.pi P' (CicL.shift Q'))) = _
        rw [shift_pi_shift, shift_pi_shift]
      rw [hk2eq] at hvar1
      have hmid : CicL.HasType (CicL.shift P :: k2 :: Γ)
          (.app (.var 1) (.app (CicL.shift (CicL.shift fP)) (.var 0)))
          (CicL.shift (CicL.shift Q')) := subst0_app_shift hvar1 harg
      have hgQ2' : CicL.HasType (CicL.shift P :: k2 :: Γ)
          (CicL.shift (CicL.shift gQ))
          (.pi (CicL.shift (CicL.shift Q')) (CicL.shift (CicL.shift (CicL.shift Q)))) := by
        rw [shift_pi_shift, shift_pi_shift] at hgQ2
        exact hgQ2
      have hres := subst0_app_shift hgQ2' hmid
      have hgoal : CicL.shift (CicL.shift Q) =
          CicL.ren (CicL.liftRen (· + 1)) (CicL.shift Q) := (ren_lift_shift_comm Q).symm
      rw [hgoal] at hres
      exact hres
    exact ⟨max u v, _, _, hImp1, hImp2, hTo, hFrom⟩
  | @existsPure Γ A B u hPureA hA hB ih =>
    have hΓ' : PureCtx (A :: Γ) := by
      intro X hX
      cases hX with
      | head => exact hPureA
      | tail _ hmem => exact hΓ X hmem
    rcases ih hΓ' with ⟨v, fB, gB, hBty, hB'ty, hfB, hgB⟩
    have hAeq : bwdL (fwdL A) = A := bwdL_fwdL_pure hPureA
    dsimp only [fwdL, bwdL]; rw [hAeq]
    have hSig1 : CicL.HasType Γ (.sigma A B) (.type (max u v)) := .sigma hA hBty
    have hSig2 : CicL.HasType Γ (.sigma A (bwdL (fwdL B))) (.type (max u v)) := .sigma hA hB'ty
    let s1 := CicL.Term.sigma A B
    let s2 := CicL.Term.sigma A (bwdL (fwdL B))
    have hTo : CicL.HasType Γ
        (.lam s1 (.pair (.fst (.var 0))
          (.app (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) fB)) (.snd (.var 0)))))
        (.pi s1 (CicL.shift s2)) := by
      refine .lam hSig1 ?_
      have hvar0 : CicL.HasType (s1 :: Γ) (.var 0) (.sigma (CicL.shift A) (CicL.ren (CicL.liftRen (· + 1)) B)) :=
        .var rfl
      have hfst : CicL.HasType (s1 :: Γ) (.fst (.var 0)) (CicL.shift A) := .fst hvar0
      have hsnd : CicL.HasType (s1 :: Γ) (.snd (.var 0))
          (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) B)) := .snd hvar0
      have hfB1 := hfB.ren (renOk_insert Γ A s1)
      have hfBsub := hfB1.subst0 hfst
      have hfBty : CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) (.pi B (CicL.shift (bwdL (fwdL B))))) =
          .pi (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) B))
              (CicL.shift (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B))))) := by
        dsimp only [CicL.ren, CicL.subst0, CicL.subst, CicL.shift]
        apply congrArg (CicL.Term.pi _)
        rw [CicL.ren_comp, CicL.ren_subst, CicL.subst_ren, CicL.subst_ren]
        apply CicL.subst_ext
        intro x
        cases x with
        | zero => rfl
        | succ n => rfl
      rw [hfBty] at hfBsub
      have hsnd' := subst0_app_shift hfBsub hsnd
      have hB'w := hB'ty.ren (renOk_insert Γ A s1)
      exact .pair hA.weaken hB'w hfst hsnd'
    have hFrom : CicL.HasType Γ
        (.lam s2 (.pair (.fst (.var 0))
          (.app (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) gB)) (.snd (.var 0)))))
        (.pi s2 (CicL.shift s1)) := by
      refine .lam hSig2 ?_
      have hvar0 : CicL.HasType (s2 :: Γ) (.var 0)
          (.sigma (CicL.shift A) (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B)))) :=
        .var rfl
      have hfst : CicL.HasType (s2 :: Γ) (.fst (.var 0)) (CicL.shift A) := .fst hvar0
      have hsnd : CicL.HasType (s2 :: Γ) (.snd (.var 0))
          (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B)))) := .snd hvar0
      have hgB1 := hgB.ren (renOk_insert Γ A s2)
      have hgBsub := hgB1.subst0 hfst
      have hgBty : CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) (.pi (bwdL (fwdL B)) (CicL.shift B))) =
          .pi (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) (bwdL (fwdL B))))
              (CicL.shift (CicL.subst0 (.fst (.var 0)) (CicL.ren (CicL.liftRen (· + 1)) B))) := by
        dsimp only [CicL.ren, CicL.subst0, CicL.subst, CicL.shift]
        apply congrArg (CicL.Term.pi _)
        rw [CicL.ren_comp, CicL.ren_subst, CicL.subst_ren, CicL.subst_ren]
        apply CicL.subst_ext
        intro x
        cases x with
        | zero => rfl
        | succ n => rfl
      rw [hgBty] at hgBsub
      have hsnd' := subst0_app_shift hgBsub hsnd
      have hBw := hBty.ren (renOk_insert Γ A s2)
      exact .pair hA.weaken hBw hfst hsnd'
    exact ⟨max u v, _, _, hSig1, hSig2, hTo, hFrom⟩
  | @conj Γ P Q hP hQ ihP ihQ =>
    rcases ihP hΓ with ⟨u, fP, gP, hPty, hP'ty, hfP, hgP⟩
    rcases ihQ hΓ with ⟨v, fQ, gQ, hQty, hQ'ty, hfQ, hgQ⟩
    let P' := bwdL (fwdL P)
    let Q' := bwdL (fwdL Q)
    have hshiftQ : bwdL (fwdL (CicL.shift Q)) = CicL.shift Q' := by
      rw [fwdL_shift, bwdL_shift]
    dsimp only [fwdL, bwdL]; rw [hshiftQ]
    have hC1 : CicL.HasType Γ (.sigma P (CicL.shift Q)) (.type (max u v)) :=
      .sigma hPty hQty.weaken
    have hC2 : CicL.HasType Γ (.sigma P' (CicL.shift Q')) (.type (max u v)) :=
      .sigma hP'ty hQ'ty.weaken
    let s1 := CicL.Term.sigma P (CicL.shift Q)
    let s2 := CicL.Term.sigma P' (CicL.shift Q')
    have hTo : CicL.HasType Γ
        (.lam s1 (.pair (.app (CicL.shift fP) (.fst (.var 0))) (.app (CicL.shift fQ) (.snd (.var 0)))))
        (.pi s1 (CicL.shift s2)) := by
      refine .lam hC1 ?_
      have hvar0 : CicL.HasType (s1 :: Γ) (.var 0)
          (.sigma (CicL.shift P) (CicL.shift (CicL.shift Q))) := by
        have hv : CicL.HasType (s1 :: Γ) (.var 0) (CicL.shift (.sigma P (CicL.shift Q))) := .var rfl
        rw [shift_sigma_shift] at hv
        exact hv
      have hfst := CicL.HasType.fst hvar0
      have hsnd : CicL.HasType (s1 :: Γ) (.snd (.var 0)) (CicL.shift Q) := by
        have h := CicL.HasType.snd hvar0
        rw [CicL.subst0_shift] at h
        exact h
      have hfP' : CicL.HasType (s1 :: Γ) (CicL.shift fP)
          (.pi (CicL.shift P) (CicL.shift (CicL.shift P'))) := by
        have h := hfP.weaken (B := s1)
        rw [shift_pi_shift] at h
        exact h
      have hfQ' : CicL.HasType (s1 :: Γ) (CicL.shift fQ)
          (.pi (CicL.shift Q) (CicL.shift (CicL.shift Q'))) := by
        have h := hfQ.weaken (B := s1)
        rw [shift_pi_shift] at h
        exact h
      have h1 := subst0_app_shift hfP' hfst
      have h2 := subst0_app_shift hfQ' hsnd
      have hQ'w : CicL.HasType (CicL.shift P' :: s1 :: Γ)
          (CicL.ren (CicL.liftRen (· + 1)) (CicL.shift Q')) (.type v) := by
        rw [ren_lift_shift_comm]
        exact hQ'ty.weaken.weaken
      have hpair : CicL.HasType (s1 :: Γ)
          (.pair (.app (CicL.shift fP) (.fst (.var 0))) (.app (CicL.shift fQ) (.snd (.var 0))))
          (.sigma (CicL.shift P') (CicL.ren (CicL.liftRen (· + 1)) (CicL.shift Q'))) :=
        .pair hP'ty.weaken hQ'w h1 (by rw [subst0_ren_lift_shift]; exact h2)
      exact hpair
    have hFrom : CicL.HasType Γ
        (.lam s2 (.pair (.app (CicL.shift gP) (.fst (.var 0))) (.app (CicL.shift gQ) (.snd (.var 0)))))
        (.pi s2 (CicL.shift s1)) := by
      refine .lam hC2 ?_
      have hvar0 : CicL.HasType (s2 :: Γ) (.var 0)
          (.sigma (CicL.shift P') (CicL.shift (CicL.shift Q'))) := by
        have hv : CicL.HasType (s2 :: Γ) (.var 0) (CicL.shift (.sigma P' (CicL.shift Q'))) := .var rfl
        rw [shift_sigma_shift] at hv
        exact hv
      have hfst := CicL.HasType.fst hvar0
      have hsnd : CicL.HasType (s2 :: Γ) (.snd (.var 0)) (CicL.shift Q') := by
        have h := CicL.HasType.snd hvar0
        rw [CicL.subst0_shift] at h
        exact h
      have hgP' : CicL.HasType (s2 :: Γ) (CicL.shift gP)
          (.pi (CicL.shift P') (CicL.shift (CicL.shift P))) := by
        have h := hgP.weaken (B := s2)
        rw [shift_pi_shift] at h
        exact h
      have hgQ' : CicL.HasType (s2 :: Γ) (CicL.shift gQ)
          (.pi (CicL.shift Q') (CicL.shift (CicL.shift Q))) := by
        have h := hgQ.weaken (B := s2)
        rw [shift_pi_shift] at h
        exact h
      have h1 := subst0_app_shift hgP' hfst
      have h2 := subst0_app_shift hgQ' hsnd
      have hQw : CicL.HasType (CicL.shift P :: s2 :: Γ)
          (CicL.ren (CicL.liftRen (· + 1)) (CicL.shift Q)) (.type v) := by
        rw [ren_lift_shift_comm]
        exact hQty.weaken.weaken
      exact .pair hPty.weaken hQw h1 (by rw [subst0_ren_lift_shift]; exact h2)
    exact ⟨max u v, _, _, hC1, hC2, hTo, hFrom⟩
  | @rec1 Γ P hP ihP =>
    rcases ihP hΓ with ⟨u, fP, gP, hPty, hP'ty, hfP, hgP⟩
    let P' := bwdL (fwdL P)
    dsimp only [fwdL, bwdL]
    have hR1 : CicL.HasType Γ (.rec1 P) (.type u) := .rec1 hPty
    have hR2 : CicL.HasType Γ (.rec1 P') (.type u) := .rec1 hP'ty
    have hTo : CicL.HasType Γ
        (.lam (.rec1 P) (.mkRec1 (.app (CicL.shift fP) (.proj1 (.var 0)))))
        (.pi (.rec1 P) (CicL.shift (.rec1 P'))) := by
      refine .lam hR1 (.mkRec1 ?_)
      have hfP' : CicL.HasType (.rec1 P :: Γ) (CicL.shift fP)
          (.pi (CicL.shift P) (CicL.shift (CicL.shift P'))) := by
        have h := hfP.weaken (B := .rec1 P)
        rw [shift_pi_shift] at h
        exact h
      exact subst0_app_shift hfP' (.proj1 (.var rfl))
    have hFrom : CicL.HasType Γ
        (.lam (.rec1 P') (.mkRec1 (.app (CicL.shift gP) (.proj1 (.var 0)))))
        (.pi (.rec1 P') (CicL.shift (.rec1 P))) := by
      refine .lam hR2 (.mkRec1 ?_)
      have hgP' : CicL.HasType (.rec1 P' :: Γ) (CicL.shift gP)
          (.pi (CicL.shift P') (CicL.shift (CicL.shift P))) := by
        have h := hgP.weaken (B := .rec1 P')
        rw [shift_pi_shift] at h
        exact h
      exact subst0_app_shift hgP' (.proj1 (.var rfl))
    exact ⟨u, _, _, hR1, hR2, hTo, hFrom⟩

/-- **Theorem 1c (Conservativity, `CicL` direction):**
    For every closed Stratum L proposition `φ` in `CicL`,
    `φ` is provable in `CicL` if and only if `fwdL φ` is provable in `CcttL`. -/
theorem conservativityL_cic {φ : CicL.Term} (hφ : LProp [] φ) :
    (∃ t, CicL.HasType [] t φ) ↔ (∃ e, CcttL.HasTypeC [] e (fwdL φ)) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fwdL t, fwdL_sound ht⟩
  · rintro ⟨e, he⟩
    have hnil : PureCtx [] := fun _ h => by cases h
    rcases hφ.typeEquiv hnil with ⟨_, _, g, _, _, _, hg⟩
    have ht' : CicL.HasType [] (bwdL e) (bwdL (fwdL φ)) := bwdL_sound he
    exact ⟨.app g (bwdL e), subst0_app_shift hg ht'⟩

/-- **Theorem 1c (Conservativity, `CcttL` direction):**
    For every closed `CcttL` proposition/type `ψ`,
    `ψ` is provable in `CcttL` if and only if `bwdL ψ` is provable in `CicL`. -/
theorem conservativityL_cctt (ψ : CcttL.Term) :
    (∃ e, CcttL.HasTypeC [] e ψ) ↔ (∃ t, CicL.HasType [] t (bwdL ψ)) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨bwdL e, bwdL_sound he⟩
  · rintro ⟨t, ht⟩
    have he := fwdL_sound ht
    rw [fwdL_bwdL] at he
    exact ⟨fwdL t, he⟩

/-- **Theorem 1c (Combined Bidirectional Conservativity on Stratum L):**
    Packages both directions of logical conservativity between `CicL` and `CcttL`. -/
theorem conservativityL :
    (∀ φ, LProp [] φ → ((∃ t, CicL.HasType [] t φ) ↔ (∃ e, CcttL.HasTypeC [] e (fwdL φ)))) ∧
    (∀ ψ, (∃ e, CcttL.HasTypeC [] e ψ) ↔ (∃ t, CicL.HasType [] t (bwdL ψ))) :=
  ⟨fun _ hφ => conservativityL_cic hφ, fun ψ => conservativityL_cctt ψ⟩

end TransL
end CicCubical
