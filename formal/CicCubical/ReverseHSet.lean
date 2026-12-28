import CicCubical.TransS
import CicCubical.NonConservativity

/-!
# Reverse hSet Translation, Type-Equality-Free Conservativity, and Stratum H Obstruction
# (Theorems 6a, 3b, and 6b)

This file formalizes:
1. **`CicS` Metatheory Helpers:**
   - Renaming admissibility (`cicS_ren` / `cicS_defConv_ren`) and weakening for `CicS`,
   - Derived **UIP** (`cicS_uip`) inside `CicS` for every `Prop`-valued `Eq` (proved from
     `prf_irrel`, `beta_pi`, `cong_app`, `cong_prf`),
   - Classical `emAx : ∀ P : Prop, DecTy (prf P)` at `Type 0` and `HasTypeS_EM Γ t A :=
     CicS.HasTypeS (Γ ++ [emAx]) t A`.
2. **`CcttHSet` (Stratum `L + S_hSet`) and `bwdHSet` (Theorem 6a):**
   - Formal de Bruijn calculus for the hSet-guarded cubical fragment: `Type u`, `Ω`/`El`
     (with derived `CcttHSet.el_proof_irrel` from `rec1_eta + pi_eta + empty_eta`),
     `Empty`/`Unit`/`Bool`/`Nat`, `Pi`, `Sigma`, `Rec1`, `Path` with `refl`/`coe`/`hcom`
     and hSet-restricted `hsetWitness` (via syntactic `IsHSetH`, explicitly excluding `.type u`),
     propositional truncation `trunc`, 0-truncated HIT quotients `quot`/`qMk`/`qLift`/`qSound`,
     classical `lem`, and set-level `ac` (requiring explicit `IsSet A` and `∀ a, IsSet (B a)`
     witnesses).
   - `bwdHSet : Nat → HTerm → CicS.Term` mapping `Path ↦ Eq`, `coe`/`hcom ↦ Eq.rec`,
     `Ω`/`El ↦ Prop`/proofs (via `prfToEl`/`elToPrf`), `trunc ↦ Nonempty`,
     0-truncated HIT quotients `↦ Quot`, `lem ↦ Classical.em + Classical.choice`,
     and `ac ↦ Classical.choice`.
   - **Theorem 6a (`bwdHSet_sound`, `bwdHSet_conv_sound`):** Full typing and conversion
     soundness `CcttHSet → CicS + em` (metatheory axioms: `[propext, Quot.sound]`; translated
     object-language terms may use `CicS.choice` and `emAx`).
3. **Reverse Soundness & Coded-vs.-Tagged Model Invariance (Theorem 3b):**
   - **`reverseSoundness_and_modelInvariance`:** Combines (a) reverse soundness on closed
     `CcttHSet` propositions (`CcttHSet ⊢ ψ → CicS + em ⊢ bwdHSet 0 ψ`) with (b) semantic
     invariance of every `NoUnivOrEmpty2` proposition across the extensional coded ZFC model
     (`td = false`, where `Empty1 = Empty2`) and the tagged intensional ZFC model
     (`td = true`, where `Empty1 ≠ Empty2`), contrasting directly with `emptyEqProp`.
     (Note: this does NOT claim full syntactic conservativity `Cctt ⊢ fwdS φ → CicS ⊢ φ`.)
4. **Strict Separation of Stratum `H` (Theorem 6b):**
   - Minimal Stratum `H` calculus `CcttH` with the circle `circle : Type 0`, `base`,
     `loop : Path circle base base`, and `loopNeRefl : ¬ Path (Path circle base base) loop refl`.
   - **`homotopy_obstruction_cicS`:** Any equality-preserving translation `Φ : CcttH → CicS`
     forces `∃ t, CicS.HasTypeS [] t .empty` (inconsistency of `CicS`).
   - **`homotopy_obstruction`:** Any equality-preserving translation `Φ : CcttH → HasTypeS1`
     (levels `≤ 1`, covering `S¹ : Type 0`) is unconditionally impossible (`False`), proved
     via `cicS_uip` + the ZFC consistency model of `NonConservativity`.
-/

namespace CicCubical
namespace ReverseHSet

private theorem congrArg₂ {α β γ : Type _} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private theorem congrArg₃ {α β γ δ : Type _} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  cases ha; cases hb; cases hc; rfl

/-! ## Part 1: `CicS` Renaming Admissibility, UIP, and Classical `emAx` -/

theorem cicS_liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ x, CicS.liftRen ρ₁ x = CicS.liftRen ρ₂ x
  | 0     => rfl
  | n + 1 => congrArg (· + 1) (h n)

theorem cicS_ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t, CicS.ren ρ₁ t = CicS.ren ρ₂ t := by
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var x => exact congrArg CicS.Term.var (h x)
  | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ _ ih1 ih2 | pForallLam _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | sigma _ _ ih1 ih2 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 (cicS_liftRen_ext h)]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih =>
      dsimp only [CicS.ren]; rw [ih h]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h]
  | pForallApp _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 (cicS_liftRen_ext h), ih3 h, ih4 h]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h]
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 | natRec _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1 (cicS_liftRen_ext h), ih2 h, ih3 h, ih4 h]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h, ih3 h]
  | eqRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 (cicS_liftRen_ext h), ih3 h, ih4 h, ih5 h, ih6 h]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h, ih6 h]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h]
  | accRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1 h, ih2 h, ih3 (cicS_liftRen_ext h), ih4 h, ih5 h, ih6 h]

theorem cicS_liftRen_id : ∀ x, CicS.liftRen id x = id x
  | 0     => rfl
  | _ + 1 => rfl

theorem cicS_ren_id : ∀ t, CicS.ren id t = t := by
  intro t
  induction t with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ B ih1 ih2 | pForallLam _ B ih1 ih2 | pi _ B ih1 ih2 | lam _ B ih1 ih2
  | sigma _ B ih1 ih2 =>
      dsimp only [CicS.ren]; rw [ih1, cicS_ren_ext cicS_liftRen_id B, ih2]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih => dsimp only [CicS.ren]; rw [ih]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.ren]; rw [ih1, ih2]
  | pForallApp _ P _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, cicS_ren_ext cicS_liftRen_id P, ih2, ih3, ih4]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4]
  | boolRec C _ _ _ ih1 ih2 ih3 ih4 | natRec C _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [cicS_ren_ext cicS_liftRen_id C, ih1, ih2, ih3, ih4]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3]
  | eqRec _ P _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1, cicS_ren_ext cicS_liftRen_id P, ih2, ih3, ih4, ih5, ih6]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4, ih5]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4]
  | accRec _ _ P _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, cicS_ren_ext cicS_liftRen_id P, ih3, ih4, ih5, ih6]

theorem cicS_liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ x, CicS.liftRen ρ₁ (CicS.liftRen ρ₂ x) = CicS.liftRen (fun y => ρ₁ (ρ₂ y)) x
  | 0     => rfl
  | _ + 1 => rfl

theorem cicS_ren_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ t, CicS.ren ρ₁ (CicS.ren ρ₂ t) = CicS.ren (fun x => ρ₁ (ρ₂ x)) t := by
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ B ih1 ih2 | pForallLam _ B ih1 ih2 | pi _ B ih1 ih2 | lam _ B ih1 ih2
  | sigma _ B ih1 ih2 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, cicS_ren_ext (cicS_liftRen_comp ρ₁ ρ₂) B]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih => dsimp only [CicS.ren]; rw [ih]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.ren]; rw [ih1, ih2]
  | pForallApp _ P _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, cicS_ren_ext (cicS_liftRen_comp ρ₁ ρ₂) P, ih3, ih4]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4]
  | boolRec C _ _ _ ih1 ih2 ih3 ih4 | natRec C _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, cicS_ren_ext (cicS_liftRen_comp ρ₁ ρ₂) C, ih2, ih3, ih4]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3]
  | eqRec _ P _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, cicS_ren_ext (cicS_liftRen_comp ρ₁ ρ₂) P, ih3, ih4, ih5, ih6]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4, ih5]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, ih4]
  | accRec _ _ P _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren]; rw [ih1, ih2, ih3, cicS_ren_ext (cicS_liftRen_comp ρ₁ ρ₂) P, ih4, ih5, ih6]

theorem cicS_liftSub_ext {σ₁ σ₂ : Nat → CicS.Term} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, CicS.liftSub σ₁ x = CicS.liftSub σ₂ x
  | 0     => rfl
  | n + 1 => congrArg CicS.shift (h n)

theorem cicS_subst_ext {σ₁ σ₂ : Nat → CicS.Term} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t, CicS.subst σ₁ t = CicS.subst σ₂ t := by
  intro t
  induction t generalizing σ₁ σ₂ with
  | var x => exact h x
  | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ _ ih1 ih2 | pForallLam _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | sigma _ _ ih1 ih2 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 (cicS_liftSub_ext h)]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih => dsimp only [CicS.subst]; rw [ih h]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h]
  | pForallApp _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 (cicS_liftSub_ext h), ih3 h, ih4 h]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h]
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 | natRec _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1 (cicS_liftSub_ext h), ih2 h, ih3 h, ih4 h]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h, ih3 h]
  | eqRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 (cicS_liftSub_ext h), ih3 h, ih4 h, ih5 h, ih6 h]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h, ih6 h]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h]
  | accRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.subst]; rw [ih1 h, ih2 h, ih3 (cicS_liftSub_ext h), ih4 h, ih5 h, ih6 h]

theorem cicS_liftSub_id : ∀ x, CicS.liftSub CicS.Term.var x = CicS.Term.var x
  | 0     => rfl
  | _ + 1 => rfl

theorem cicS_subst_id : ∀ t, CicS.subst CicS.Term.var t = t := by
  intro t
  induction t with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ B ih1 ih2 | pForallLam _ B ih1 ih2 | pi _ B ih1 ih2 | lam _ B ih1 ih2
  | sigma _ B ih1 ih2 =>
      dsimp only [CicS.subst]; rw [ih1, cicS_subst_ext cicS_liftSub_id B, ih2]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih => dsimp only [CicS.subst]; rw [ih]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.subst]; rw [ih1, ih2]
  | pForallApp _ P _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1, cicS_subst_ext cicS_liftSub_id P, ih2, ih3, ih4]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1, ih2, ih3, ih4]
  | boolRec C _ _ _ ih1 ih2 ih3 ih4 | natRec C _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [cicS_subst_ext cicS_liftSub_id C, ih1, ih2, ih3, ih4]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.subst]; rw [ih1, ih2, ih3]
  | eqRec _ P _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.subst]; rw [ih1, cicS_subst_ext cicS_liftSub_id P, ih2, ih3, ih4, ih5, ih6]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.subst]; rw [ih1, ih2, ih3, ih4]
  | accRec _ _ P _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.subst]; rw [ih1, ih2, cicS_subst_ext cicS_liftSub_id P, ih3, ih4, ih5, ih6]

theorem cicS_liftSub_ren (σ : Nat → CicS.Term) (ρ : Nat → Nat) :
    ∀ x, CicS.liftSub σ (CicS.liftRen ρ x) = CicS.liftSub (fun y => σ (ρ y)) x
  | 0     => rfl
  | _ + 1 => rfl

theorem cicS_subst_ren (σ : Nat → CicS.Term) (ρ : Nat → Nat) :
    ∀ t, CicS.subst σ (CicS.ren ρ t) = CicS.subst (fun x => σ (ρ x)) t := by
  intro t
  induction t generalizing σ ρ with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ B ih1 ih2 | pForallLam _ B ih1 ih2 | pi _ B ih1 ih2 | lam _ B ih1 ih2
  | sigma _ B ih1 ih2 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, cicS_subst_ext (cicS_liftSub_ren σ ρ) B]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih => dsimp only [CicS.ren, CicS.subst]; rw [ih]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2]
  | pForallApp _ P _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, cicS_subst_ext (cicS_liftSub_ren σ ρ) P, ih3, ih4]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4]
  | boolRec C _ _ _ ih1 ih2 ih3 ih4 | natRec C _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, cicS_subst_ext (cicS_liftSub_ren σ ρ) C, ih2, ih3, ih4]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3]
  | eqRec _ P _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, cicS_subst_ext (cicS_liftSub_ren σ ρ) P, ih3, ih4, ih5, ih6]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4]
  | accRec _ _ P _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, cicS_subst_ext (cicS_liftSub_ren σ ρ) P, ih4, ih5, ih6]

theorem cicS_ren_liftSub (ρ : Nat → Nat) (σ : Nat → CicS.Term) :
    ∀ x, CicS.ren (CicS.liftRen ρ) (CicS.liftSub σ x) = CicS.liftSub (fun y => CicS.ren ρ (σ y)) x
  | 0     => rfl
  | n + 1 => by
      dsimp only [CicS.liftSub, CicS.shift]
      rw [cicS_ren_comp, cicS_ren_comp]
      exact cicS_ren_ext (fun _ => rfl) (σ n)

theorem cicS_ren_subst (ρ : Nat → Nat) (σ : Nat → CicS.Term) :
    ∀ t, CicS.ren ρ (CicS.subst σ t) = CicS.subst (fun x => CicS.ren ρ (σ x)) t := by
  intro t
  induction t generalizing ρ σ with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | pForall _ B ih1 ih2 | pForallLam _ B ih1 ih2 | pi _ B ih1 ih2 | lam _ B ih1 ih2
  | sigma _ B ih1 ih2 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, cicS_subst_ext (cicS_ren_liftSub ρ σ) B]
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih => dsimp only [CicS.ren, CicS.subst]; rw [ih]
  | prfFalseElim _ _ ih1 ih2 | emptyRec _ _ ih1 ih2 | empty1Rec _ _ ih1 ih2
  | empty2Rec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | quot _ _ ih1 ih2 | nonemptyIntro _ _ ih1 ih2 | choice _ _ ih1 ih2 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2]
  | pForallApp _ P _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, cicS_subst_ext (cicS_ren_liftSub ρ σ) P, ih3, ih4]
  | propext _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4]
  | boolRec C _ _ _ ih1 ih2 ih3 ih4 | natRec C _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, cicS_subst_ext (cicS_ren_liftSub ρ σ) C, ih2, ih3, ih4]
  | eq _ _ _ ih1 ih2 ih3 | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3]
  | eqRec _ P _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, cicS_subst_ext (cicS_ren_liftSub ρ σ) P, ih3, ih4, ih5, ih6]
  | quotLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | quotSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | accIntro _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, ih4]
  | accRec _ _ P _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CicS.ren, CicS.subst]; rw [ih1, ih2, ih3, cicS_subst_ext (cicS_ren_liftSub ρ σ) P, ih4, ih5, ih6]

theorem cicS_ren_shift (ρ : Nat → Nat) (t : CicS.Term) :
    CicS.ren (CicS.liftRen ρ) (CicS.shift t) = CicS.shift (CicS.ren ρ t) := by
  dsimp only [CicS.shift]; rw [cicS_ren_comp, cicS_ren_comp]
  exact cicS_ren_ext (fun _ => rfl) t

theorem cicS_subst_shift (σ : Nat → CicS.Term) (t : CicS.Term) :
    CicS.subst (CicS.liftSub σ) (CicS.shift t) = CicS.shift (CicS.subst σ t) := by
  dsimp only [CicS.shift]; rw [cicS_subst_ren, cicS_ren_subst]
  exact cicS_subst_ext (fun _ => rfl) t

theorem cicS_subst0_shift (a t : CicS.Term) :
    CicS.subst0 a (CicS.shift t) = t := by
  dsimp only [CicS.subst0, CicS.shift]; rw [cicS_subst_ren]
  exact (cicS_subst_ext (fun _ => rfl) t).trans (cicS_subst_id t)

theorem cicS_subst0_var0_liftShift (t : CicS.Term) :
    CicS.subst0 (.var 0) (CicS.ren (CicS.liftRen (· + 1)) t) = t := by
  dsimp only [CicS.subst0]; rw [cicS_subst_ren]
  have h : CicS.subst (fun x => CicS.sub0 (.var 0) (CicS.liftRen (· + 1) x)) t =
      CicS.subst CicS.Term.var t := by
    apply cicS_subst_ext; intro x; cases x <;> rfl
  exact h.trans (cicS_subst_id t)

theorem cicS_sub0_shift (a t : CicS.Term) :
    CicS.subst (CicS.sub0 a) (CicS.shift t) = t := cicS_subst0_shift a t

theorem cicS_sub0_var0_liftShift (t : CicS.Term) :
    CicS.subst (CicS.sub0 (.var 0)) (CicS.ren (CicS.liftRen (· + 1)) t) = t :=
  cicS_subst0_var0_liftShift t

private theorem max_zero_l (u : Nat) : max 0 u = u := by omega
private theorem max_zero_r (u : Nat) : max u 0 = u := by omega

theorem cicS_ren_subst0 (ρ : Nat → Nat) (a t : CicS.Term) :
    CicS.ren ρ (CicS.subst0 a t) = CicS.subst0 (CicS.ren ρ a) (CicS.ren (CicS.liftRen ρ) t) := by
  dsimp only [CicS.subst0]; rw [cicS_ren_subst, cicS_subst_ren]
  apply cicS_subst_ext; intro x; cases x <;> rfl

theorem cicS_ren_arrow (ρ : Nat → Nat) (A B : CicS.Term) :
    CicS.ren ρ (CicS.arrow A B) = CicS.arrow (CicS.ren ρ A) (CicS.ren ρ B) := by
  dsimp only [CicS.arrow, CicS.ren]; rw [cicS_ren_shift]

theorem cicS_shift_arrow (A B : CicS.Term) :
    CicS.shift (CicS.arrow A B) = CicS.arrow (CicS.shift A) (CicS.shift B) :=
  cicS_ren_arrow (· + 1) A B

theorem cicS_subst_arrow (σ : Nat → CicS.Term) (A B : CicS.Term) :
    CicS.subst σ (CicS.arrow A B) = CicS.arrow (CicS.subst σ A) (CicS.subst σ B) := by
  dsimp only [CicS.arrow, CicS.subst]; rw [cicS_subst_shift]

theorem cicS_ren_relTy (ρ : Nat → Nat) (A : CicS.Term) :
    CicS.ren ρ (CicS.relTy A) = CicS.relTy (CicS.ren ρ A) := by
  dsimp only [CicS.relTy]; rw [cicS_ren_arrow, cicS_ren_arrow]; rfl

theorem cicS_shift_relTy (A : CicS.Term) :
    CicS.shift (CicS.relTy A) = CicS.relTy (CicS.shift A) :=
  cicS_ren_relTy (· + 1) A

theorem cicS_ren_natStepTarget (ρ : Nat → Nat) (C : CicS.Term) :
    CicS.ren (CicS.liftRen (CicS.liftRen ρ)) (CicS.natStepTarget C) =
    CicS.natStepTarget (CicS.ren (CicS.liftRen ρ) C) := by
  dsimp only [CicS.natStepTarget]; rw [cicS_ren_subst, cicS_subst_ren]
  apply cicS_subst_ext; intro x; cases x <;> rfl

theorem cicS_ren_quotRespTy (ρ : Nat → Nat) (A R B f : CicS.Term) :
    CicS.ren ρ (CicS.quotRespTy A R B f) =
    CicS.quotRespTy (CicS.ren ρ A) (CicS.ren ρ R) (CicS.ren ρ B) (CicS.ren ρ f) := by
  dsimp only [CicS.quotRespTy, CicS.ren]
  rw [cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift]
  rfl

theorem cicS_ren_accIntroArgTy (ρ : Nat → Nat) (A R a : CicS.Term) :
    CicS.ren ρ (CicS.accIntroArgTy A R a) =
    CicS.accIntroArgTy (CicS.ren ρ A) (CicS.ren ρ R) (CicS.ren ρ a) := by
  dsimp only [CicS.accIntroArgTy, CicS.ren]
  rw [cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift, cicS_ren_shift]
  rfl

theorem cicS_ren_accStepTy (ρ : Nat → Nat) (A R P : CicS.Term) :
    CicS.ren ρ (CicS.accStepTy A R P) =
    CicS.accStepTy (CicS.ren ρ A) (CicS.ren ρ R) (CicS.ren (CicS.liftRen ρ) P) := by
  dsimp only [CicS.accStepTy, CicS.ren]
  rw [cicS_ren_accIntroArgTy, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift]
  dsimp only [CicS.ren]
  congr 1; congr 1; congr 1
  · congr 1; congr 1
    rw [cicS_ren_comp, cicS_ren_comp]
    apply cicS_ren_ext; intro x; cases x <;> rfl
  · rw [cicS_ren_comp, cicS_ren_comp]
    apply cicS_ren_ext; intro x; cases x <;> rfl

def CicSRenOk (Γ₁ Γ₂ : CicS.Ctx) (ρ : Nat → Nat) : Prop :=
  ∀ x A, CicS.lookup Γ₁ x = some A → CicS.lookup Γ₂ (ρ x) = some (CicS.ren ρ A)

theorem cicSRenOk_cons {Γ₁ Γ₂ : CicS.Ctx} {ρ : Nat → Nat}
    (h : CicSRenOk Γ₁ Γ₂ ρ) (A : CicS.Term) :
    CicSRenOk (A :: Γ₁) (CicS.ren ρ A :: Γ₂) (CicS.liftRen ρ) := by
  intro x B hlook
  cases x with
  | zero =>
    dsimp only [CicS.lookup] at hlook ⊢; cases hlook
    dsimp only [CicS.liftRen]
    exact congrArg some (cicS_ren_shift ρ A).symm
  | succ n =>
    dsimp only [CicS.lookup] at hlook ⊢
    cases hn : CicS.lookup Γ₁ n with
    | none => rw [hn] at hlook; cases hlook
    | some B' =>
      rw [hn] at hlook; cases hlook
      dsimp only [CicS.liftRen, CicS.lookup]
      rw [h n B' hn]
      exact congrArg some (cicS_ren_shift ρ B').symm

theorem cicSRenOk_shift (Γ : CicS.Ctx) (A : CicS.Term) :
    CicSRenOk Γ (A :: Γ) (· + 1) := by
  intro x B hlook
  dsimp only [CicS.lookup]; rw [hlook]; rfl

/- Renaming admissibility for `CicS.HasTypeS` and `CicS.DefConvS`. -/
mutual
  theorem cicS_ren {Γ₁ Γ₂ : CicS.Ctx} {ρ : Nat → Nat} (hρ : CicSRenOk Γ₁ Γ₂ ρ)
      {t A : CicS.Term} (h : CicS.HasTypeS Γ₁ t A) :
      CicS.HasTypeS Γ₂ (CicS.ren ρ t) (CicS.ren ρ A) := by
    match h with
    | .var hlook => exact .var (hρ _ _ hlook)
    | .type => exact .type
    | .prop => exact .prop
    | .pTrue => exact .pTrue
    | .pFalse => exact .pFalse
    | .pForall hA hP => exact .pForall (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hP)
    | .prf hp => exact .prf (cicS_ren hρ hp)
    | .prfTrue => exact .prfTrue
    | .prfFalseElim hC hh => exact .prfFalseElim (cicS_ren hρ hC) (cicS_ren hρ hh)
    | .pForallLam hA hP hb =>
      exact .pForallLam (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hP) (cicS_ren (cicSRenOk_cons hρ _) hb)
    | .pForallApp hA hP hf ha =>
      dsimp only [CicS.ren]; rw [cicS_ren_subst0]
      exact .pForallApp (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hP)
        (cicS_ren hρ hf) (cicS_ren hρ ha)
    | .propext hP hQ h1 h2 =>
      have h1' := cicS_ren hρ h1; rw [cicS_ren_arrow] at h1'
      have h2' := cicS_ren hρ h2; rw [cicS_ren_arrow] at h2'
      exact .propext (cicS_ren hρ hP) (cicS_ren hρ hQ) h1' h2'
    | .empty => exact .empty
    | .emptyRec hC he => exact .emptyRec (cicS_ren hρ hC) (cicS_ren hρ he)
    | .empty1 => exact .empty1
    | .empty1Rec hC he => exact .empty1Rec (cicS_ren hρ hC) (cicS_ren hρ he)
    | .empty2 => exact .empty2
    | .empty2Rec hC he => exact .empty2Rec (cicS_ren hρ hC) (cicS_ren hρ he)
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec hC ht hf hb =>
      have ht' := cicS_ren hρ ht; rw [cicS_ren_subst0] at ht'
      have hf' := cicS_ren hρ hf; rw [cicS_ren_subst0] at hf'
      have hr := CicS.HasTypeS.boolRec (cicS_ren (cicSRenOk_cons hρ .bool) hC) ht' hf' (cicS_ren hρ hb)
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc (cicS_ren hρ hn)
    | .natRec hC hz hs hn =>
      have hz' := cicS_ren hρ hz; rw [cicS_ren_subst0] at hz'
      have hs' := cicS_ren hρ hs
      dsimp only [CicS.ren] at hs'; rw [cicS_ren_natStepTarget] at hs'
      have hr := CicS.HasTypeS.natRec (cicS_ren (cicSRenOk_cons hρ .nat) hC) hz' hs' (cicS_ren hρ hn)
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .pi hA hB => exact .pi (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
    | .lam hA hB hb =>
      exact .lam (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren (cicSRenOk_cons hρ _) hb)
    | .app hA hB hf ha =>
      have hr := CicS.HasTypeS.app (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
        (cicS_ren hρ hf) (cicS_ren hρ ha)
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .sigma hA hB => exact .sigma (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
    | .pair hA hB ha hb =>
      have hb' := cicS_ren hρ hb; rw [cicS_ren_subst0] at hb'
      exact .pair (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren hρ ha) hb'
    | .fst hA hB hp => exact .fst (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren hρ hp)
    | .snd hA hB hp =>
      have hr := CicS.HasTypeS.snd (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren hρ hp)
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .rec1 hA => exact .rec1 (cicS_ren hρ hA)
    | .mkRec1 hA ha => exact .mkRec1 (cicS_ren hρ hA) (cicS_ren hρ ha)
    | .proj1 hA hr => exact .proj1 (cicS_ren hρ hA) (cicS_ren hρ hr)
    | .eq hA ha hb => exact .eq (cicS_ren hρ hA) (cicS_ren hρ ha) (cicS_ren hρ hb)
    | .refl hA ha => exact .refl (cicS_ren hρ hA) (cicS_ren hρ ha)
    | .eqRec hA hP ha hb hq hu =>
      have hu' := cicS_ren hρ hu; rw [cicS_ren_subst0] at hu'
      have hr := CicS.HasTypeS.eqRec (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hP)
        (cicS_ren hρ ha) (cicS_ren hρ hb) (cicS_ren hρ hq) hu'
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .quot hA hR =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      exact .quot (cicS_ren hρ hA) hR'
    | .quotMk hA hR ha =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      exact .quotMk (cicS_ren hρ hA) hR' (cicS_ren hρ ha)
    | .quotLift hA hR hB hf hresp hq =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      have hf' := cicS_ren hρ hf; rw [cicS_ren_arrow] at hf'
      have hr' := cicS_ren hρ hresp; rw [cicS_ren_quotRespTy] at hr'
      exact .quotLift (cicS_ren hρ hA) hR' (cicS_ren hρ hB) hf' hr' (cicS_ren hρ hq)
    | .quotSound hA hR ha hb hh =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      exact .quotSound (cicS_ren hρ hA) hR' (cicS_ren hρ ha) (cicS_ren hρ hb) (cicS_ren hρ hh)
    | .acc hA hR ha =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      exact .acc (cicS_ren hρ hA) hR' (cicS_ren hρ ha)
    | .accIntro hA hR ha hf =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      have hf' := cicS_ren hρ hf; rw [cicS_ren_accIntroArgTy] at hf'
      exact .accIntro (cicS_ren hρ hA) hR' (cicS_ren hρ ha) hf'
    | .accRec hA hR hP ha hh hstep =>
      have hR' := cicS_ren hρ hR; rw [cicS_ren_relTy] at hR'
      have hs' := cicS_ren hρ hstep; rw [cicS_ren_accStepTy] at hs'
      have hr := CicS.HasTypeS.accRec (cicS_ren hρ hA) hR' (cicS_ren (cicSRenOk_cons hρ _) hP)
        (cicS_ren hρ ha) (cicS_ren hρ hh) hs'
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .nonempty hA => exact .nonempty (cicS_ren hρ hA)
    | .nonemptyIntro hA ha => exact .nonemptyIntro (cicS_ren hρ hA) (cicS_ren hρ ha)
    | .choice hA hh => exact .choice (cicS_ren hρ hA) (cicS_ren hρ hh)
    | .conv ht hAB => exact .conv (cicS_ren hρ ht) (cicS_defConv_ren hρ hAB)

  theorem cicS_defConv_ren {Γ₁ Γ₂ : CicS.Ctx} {ρ : Nat → Nat} (hρ : CicSRenOk Γ₁ Γ₂ ρ)
      {t u A : CicS.Term} (h : CicS.DefConvS Γ₁ t u A) :
      CicS.DefConvS Γ₂ (CicS.ren ρ t) (CicS.ren ρ u) (CicS.ren ρ A) := by
    match h with
    | .refl ht => exact .refl (cicS_ren hρ ht)
    | .symm h1 => exact .symm (cicS_defConv_ren hρ h1)
    | .trans h1 h2 => exact .trans (cicS_defConv_ren hρ h1) (cicS_defConv_ren hρ h2)
    | .conv_ty h1 hAB => exact .conv_ty (cicS_defConv_ren hρ h1) (cicS_defConv_ren hρ hAB)
    | .beta_pi hA hB hb ha =>
      have hr := CicS.DefConvS.beta_pi (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
        (cicS_ren (cicSRenOk_cons hρ _) hb) (cicS_ren hρ ha)
      rw [← cicS_ren_subst0, ← cicS_ren_subst0] at hr; exact hr
    | .beta_fst hA hB ha hb =>
      have hb' := cicS_ren hρ hb; rw [cicS_ren_subst0] at hb'
      exact .beta_fst (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren hρ ha) hb'
    | .beta_snd hA hB ha hb =>
      have hb' := cicS_ren hρ hb; rw [cicS_ren_subst0] at hb'
      have hr := CicS.DefConvS.beta_snd (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
        (cicS_ren hρ ha) hb'
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .beta_proj1 hA ha => exact .beta_proj1 (cicS_ren hρ hA) (cicS_ren hρ ha)
    | .beta_bool_true hC ht hf =>
      have ht' := cicS_ren hρ ht; rw [cicS_ren_subst0] at ht'
      have hf' := cicS_ren hρ hf; rw [cicS_ren_subst0] at hf'
      have hr := CicS.DefConvS.beta_bool_true (cicS_ren (cicSRenOk_cons hρ .bool) hC) ht' hf'
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .beta_bool_false hC ht hf =>
      have ht' := cicS_ren hρ ht; rw [cicS_ren_subst0] at ht'
      have hf' := cicS_ren hρ hf; rw [cicS_ren_subst0] at hf'
      have hr := CicS.DefConvS.beta_bool_false (cicS_ren (cicSRenOk_cons hρ .bool) hC) ht' hf'
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .beta_nat_zero hC hz hs =>
      have hz' := cicS_ren hρ hz; rw [cicS_ren_subst0] at hz'
      have hs' := cicS_ren hρ hs
      dsimp only [CicS.ren] at hs'; rw [cicS_ren_natStepTarget] at hs'
      have hr := CicS.DefConvS.beta_nat_zero (cicS_ren (cicSRenOk_cons hρ .nat) hC) hz' hs'
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .beta_nat_succ hC hz hs hn =>
      have hz' := cicS_ren hρ hz; rw [cicS_ren_subst0] at hz'
      have hs' := cicS_ren hρ hs
      dsimp only [CicS.ren] at hs'; rw [cicS_ren_natStepTarget] at hs'
      have hr := CicS.DefConvS.beta_nat_succ (cicS_ren (cicSRenOk_cons hρ .nat) hC) hz' hs' (cicS_ren hρ hn)
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .pi_eta hA hB hf =>
      have hr := CicS.DefConvS.pi_eta (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren hρ hf)
      dsimp only [CicS.ren]; rw [cicS_ren_shift]; exact hr
    | .sigma_eta hA hB hp =>
      exact .sigma_eta (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB) (cicS_ren hρ hp)
    | .rec1_eta hA hr => exact .rec1_eta (cicS_ren hρ hA) (cicS_ren hρ hr)
    | .prf_irrel hp hu hv => exact .prf_irrel (cicS_ren hρ hp) (cicS_ren hρ hu) (cicS_ren hρ hv)
    | .empty_irrel hu hv => exact .empty_irrel (cicS_ren hρ hu) (cicS_ren hρ hv)
    | .cong_pi hA hB => exact .cong_pi (cicS_defConv_ren hρ hA) (cicS_defConv_ren (cicSRenOk_cons hρ _) hB)
    | .cong_sigma hA hB => exact .cong_sigma (cicS_defConv_ren hρ hA) (cicS_defConv_ren (cicSRenOk_cons hρ _) hB)
    | .cong_rec1 hA => exact .cong_rec1 (cicS_defConv_ren hρ hA)
    | .cong_prf hp => exact .cong_prf (cicS_defConv_ren hρ hp)
    | .cong_app hA hB hf ha =>
      have hr := CicS.DefConvS.cong_app (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
        (cicS_defConv_ren hρ hf) (cicS_defConv_ren hρ ha)
      exact (cicS_ren_subst0 ρ _ _).symm ▸ hr
    | .cong_lam hA hB hb =>
      exact .cong_lam (cicS_ren hρ hA) (cicS_ren (cicSRenOk_cons hρ _) hB)
        (cicS_defConv_ren (cicSRenOk_cons hρ _) hb)
    | .cong_mkRec1 hA ha =>
      exact .cong_mkRec1 (cicS_ren hρ hA) (cicS_defConv_ren hρ ha)
end

theorem cicS_weaken {Γ : CicS.Ctx} {B t A : CicS.Term} (h : CicS.HasTypeS Γ t A) :
    CicS.HasTypeS (B :: Γ) (CicS.shift t) (CicS.shift A) :=
  cicS_ren (cicSRenOk_shift Γ B) h

/-- **Derived UIP for every `Prop` in `CicS`:**
    Proved directly inside `CicS` using `prf_irrel`, `beta_pi`, `cong_app`, and `cong_prf`! -/
theorem cicS_prop_uip {Γ : CicS.Ctx} {P u v : CicS.Term}
    (hP : CicS.HasTypeS Γ P .prop)
    (hu : CicS.HasTypeS Γ u (.prf P))
    (hv : CicS.HasTypeS Γ v (.prf P)) :
    CicS.HasTypeS Γ (.refl (.prf P) u) (.prf (.eq (.prf P) u v)) := by
  have hPrfTy : CicS.HasTypeS Γ (.prf P) (.type 0) := .prf hP
  have hRefl : CicS.HasTypeS Γ (.refl (.prf P) u) (.prf (.eq (.prf P) u u)) := .refl hPrfTy hu
  let F : CicS.Term := .lam (.prf P) (.eq (CicS.shift (.prf P)) (CicS.shift u) (.var 0))
  have hBody : CicS.HasTypeS (.prf P :: Γ) (.eq (CicS.shift (.prf P)) (CicS.shift u) (.var 0)) .prop :=
    .eq (cicS_weaken hPrfTy) (cicS_weaken hu) (.var rfl)
  have hF : CicS.HasTypeS Γ F (.pi (.prf P) .prop) := .lam hPrfTy .prop hBody
  have hBetaU : CicS.DefConvS Γ (.app F u) (.eq (.prf P) u u) .prop := by
    have hb := CicS.DefConvS.beta_pi hPrfTy .prop hBody hu
    dsimp only [CicS.subst0, CicS.subst] at hb
    rw [cicS_sub0_shift, cicS_sub0_shift] at hb
    exact hb
  have hBetaV : CicS.DefConvS Γ (.app F v) (.eq (.prf P) u v) .prop := by
    have hb := CicS.DefConvS.beta_pi hPrfTy .prop hBody hv
    dsimp only [CicS.subst0, CicS.subst] at hb
    rw [cicS_sub0_shift, cicS_sub0_shift] at hb
    exact hb
  have hAppEq : CicS.DefConvS Γ (.app F u) (.app F v) .prop :=
    .cong_app hPrfTy .prop (.refl hF) (.prf_irrel hP hu hv)
  have hEqConv : CicS.DefConvS Γ (.eq (.prf P) u u) (.eq (.prf P) u v) .prop :=
    .trans (.symm hBetaU) (.trans hAppEq hBetaV)
  exact .conv hRefl (.cong_prf hEqConv)

/-- **Derived UIP for every `Eq` in `CicS` (used in both Theorems 6a and 6b):**
    Any two proofs `p, q : Eq A a b` are provably equal (`refl : Eq (Eq A a b) p q`). -/
theorem cicS_uip {Γ : CicS.Ctx} {A a b p q : CicS.Term} {u : Nat}
    (hA : CicS.HasTypeS Γ A (.type u))
    (ha : CicS.HasTypeS Γ a A) (hb : CicS.HasTypeS Γ b A)
    (hp : CicS.HasTypeS Γ p (.prf (.eq A a b)))
    (hq : CicS.HasTypeS Γ q (.prf (.eq A a b))) :
    CicS.HasTypeS Γ (.refl (.prf (.eq A a b)) p)
      (.prf (.eq (.prf (.eq A a b)) p q)) :=
  cicS_prop_uip (.eq hA ha hb) hp hq

/-! ### Classical `DecTy` and `emAx` inside `CicS` -/

/-- Decidability sum `DecTy u A := Σ (b : Bool), boolRec (Type u) A (A → Empty) b`. -/
def cicDecTy (u : Nat) (A : CicS.Term) : CicS.Term :=
  .sigma .bool (.boolRec (.type u) (CicS.shift A) (CicS.arrow (CicS.shift A) .empty) (.var 0))

theorem cicS_ren_decTy (ρ : Nat → Nat) (u : Nat) (A : CicS.Term) :
    CicS.ren ρ (cicDecTy u A) = cicDecTy u (CicS.ren ρ A) := by
  dsimp only [cicDecTy, CicS.ren]
  rw [cicS_ren_arrow, cicS_ren_shift]; rfl

theorem cicS_shift_decTy (u : Nat) (A : CicS.Term) :
    CicS.shift (cicDecTy u A) = cicDecTy u (CicS.shift A) :=
  cicS_ren_decTy (· + 1) u A

theorem cicS_subst_decTy (σ : Nat → CicS.Term) (u : Nat) (A : CicS.Term) :
    CicS.subst σ (cicDecTy u A) = cicDecTy u (CicS.subst σ A) := by
  dsimp only [cicDecTy, CicS.subst]
  rw [cicS_subst_arrow, cicS_subst_shift]; rfl

/-- Single closed classical excluded-middle axiom at `Type 0`:
    `emAx := Π (P : Prop), DecTy 0 (prf P)`. -/
def emAx : CicS.Term :=
  .pi .prop (cicDecTy 0 (.prf (.var 0)))

theorem cicS_ren_emAx (ρ : Nat → Nat) : CicS.ren ρ emAx = emAx := rfl
theorem cicS_shift_emAx : CicS.shift emAx = emAx := rfl

theorem cicS_decTy_typed {Γ : CicS.Ctx} {A : CicS.Term} {u : Nat}
    (hA : CicS.HasTypeS Γ A (.type u)) :
    CicS.HasTypeS Γ (cicDecTy u A) (.type u) := by
  have hShiftA : CicS.HasTypeS (.bool :: Γ) (CicS.shift A) (.type u) := cicS_weaken hA
  have hNegA : CicS.HasTypeS (.bool :: Γ) (CicS.arrow (CicS.shift A) .empty) (.type u) := by
    have hpi : CicS.HasTypeS (.bool :: Γ) (CicS.arrow (CicS.shift A) .empty) (.type (max u 0)) :=
      .pi hShiftA .empty
    rw [max_zero_r] at hpi; exact hpi
  have hBody : CicS.HasTypeS (.bool :: Γ)
      (.boolRec (.type u) (CicS.shift A) (CicS.arrow (CicS.shift A) .empty) (.var 0)) (.type u) :=
    .boolRec (v := u + 1) .type hShiftA hNegA (.var rfl)
  have hSig := CicS.HasTypeS.sigma .bool hBody
  rw [max_zero_l] at hSig; exact hSig

theorem cicS_emAx_typed {Γ : CicS.Ctx} : CicS.HasTypeS Γ emAx (.type 0) :=
  .pi .prop (cicS_decTy_typed (.prf (.var rfl)))

/-- `CicS` extended with `Classical.em` (carried as a closed assumption `emAx` at the tail
    of the context). -/
def HasTypeS_EM (Γ : CicS.Ctx) (t A : CicS.Term) : Prop :=
  CicS.HasTypeS (Γ ++ [emAx]) t A

def DefConvS_EM (Γ : CicS.Ctx) (t u A : CicS.Term) : Prop :=
  CicS.DefConvS (Γ ++ [emAx]) t u A

theorem cicS_lookup_append_left : ∀ {Γ Δ : CicS.Ctx} {x : Nat} {A : CicS.Term},
    CicS.lookup Γ x = some A → CicS.lookup (Γ ++ Δ) x = some A
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, h => h
  | _ :: Γ, Δ, n + 1, A, h => by
      dsimp only [List.cons_append, CicS.lookup] at h ⊢
      cases hn : CicS.lookup Γ n with
      | none => rw [hn] at h; cases h
      | some A' => rw [hn] at h; rw [cicS_lookup_append_left hn]; exact h

theorem cicS_lookup_emAx : ∀ (Γ : CicS.Ctx),
    CicS.lookup (Γ ++ [emAx]) Γ.length = some emAx
  | [] => rfl
  | _ :: Γ => by
      dsimp only [List.cons_append, List.length_cons, CicS.lookup]
      rw [cicS_lookup_emAx Γ]; rfl

theorem hasTypeS_to_EM {Γ t A} (h : CicS.HasTypeS Γ t A) : HasTypeS_EM Γ t A := by
  have hr := cicS_ren (ρ := id) (Γ₂ := Γ ++ [emAx])
    (fun _ _ hl => by rw [cicS_ren_id]; exact cicS_lookup_append_left hl) h
  rw [cicS_ren_id, cicS_ren_id] at hr; exact hr

/-! ### Derived Combinators inside `CicS` (`elCicS`, `prfToEl`, `elToPrf`, `mkLemTerm`, `hcomTerm`, ...) -/

def elCicS (p : CicS.Term) : CicS.Term :=
  .rec1 (.pi (.prf (.eq .prop p .pFalse)) .empty)

theorem cicS_ren_elCicS (ρ : Nat → Nat) (p : CicS.Term) :
    CicS.ren ρ (elCicS p) = elCicS (CicS.ren ρ p) := rfl

theorem cicS_subst_elCicS (σ : Nat → CicS.Term) (p : CicS.Term) :
    CicS.subst σ (elCicS p) = elCicS (CicS.subst σ p) := rfl

theorem cicS_elCicS_typed {Γ : CicS.Ctx} {p : CicS.Term} (hp : CicS.HasTypeS Γ p .prop) :
    CicS.HasTypeS Γ (elCicS p) (.type 0) :=
  .rec1 (.pi (.prf (.eq .prop hp .pFalse)) .empty)

/-- `prf p → elCicS p` inside `CicS` (constructive, zero `emAx` needed). -/
def prfToEl (p h : CicS.Term) : CicS.Term :=
  .mkRec1 (.lam (.prf (.eq .prop p .pFalse))
    (.prfFalseElim .empty (.eqRec .prop (.prf (.var 0)) (CicS.shift p) .pFalse (.var 0) (CicS.shift h))))

theorem cicS_ren_prfToEl (ρ : Nat → Nat) (p h : CicS.Term) :
    CicS.ren ρ (prfToEl p h) = prfToEl (CicS.ren ρ p) (CicS.ren ρ h) := by
  dsimp only [prfToEl, CicS.ren]; rw [cicS_ren_shift, cicS_ren_shift]; rfl

theorem cicS_subst_prfToEl (σ : Nat → CicS.Term) (p h : CicS.Term) :
    CicS.subst σ (prfToEl p h) = prfToEl (CicS.subst σ p) (CicS.subst σ h) := by
  dsimp only [prfToEl, CicS.subst]; rw [cicS_subst_shift, cicS_subst_shift]; rfl

theorem cicS_prfToEl_typed {Γ : CicS.Ctx} {p h : CicS.Term}
    (hp : CicS.HasTypeS Γ p .prop) (hh : CicS.HasTypeS Γ h (.prf p)) :
    CicS.HasTypeS Γ (prfToEl p h) (elCicS p) := by
  have hEqTy : CicS.HasTypeS Γ (.prf (.eq .prop p .pFalse)) (.type 0) :=
    .prf (.eq .prop hp .pFalse)
  have hPFalse : CicS.HasTypeS (.prf (.eq .prop p .pFalse) :: Γ)
      (.eqRec .prop (.prf (.var 0)) (CicS.shift p) .pFalse (.var 0) (CicS.shift h)) (.prf .pFalse) :=
    .eqRec .prop (.prf (.var rfl)) (cicS_weaken hp) .pFalse (.var rfl) (cicS_weaken hh)
  have hLam : CicS.HasTypeS Γ
      (.lam (.prf (.eq .prop p .pFalse))
        (.prfFalseElim .empty (.eqRec .prop (.prf (.var 0)) (CicS.shift p) .pFalse (.var 0) (CicS.shift h))))
      (.pi (.prf (.eq .prop p .pFalse)) .empty) :=
    .lam hEqTy .empty (.prfFalseElim .empty hPFalse)
  exact .mkRec1 (.pi hEqTy .empty) hLam

/-- `elCicS p → prf p` inside `CicS` using `em : emAx` and `propext`. -/
def elToPrf (em p h : CicS.Term) : CicS.Term :=
  let d := CicS.Term.app em p
  let M := CicS.arrow
    (.boolRec (.type 0) (CicS.shift (.prf p)) (CicS.arrow (CicS.shift (.prf p)) .empty) (.var 0))
    (CicS.shift (.prf p))
  let tBr := CicS.Term.lam (.prf p) (.var 0)
  let hpq := CicS.Term.lam (.prf (CicS.shift p))
    (.emptyRec (.prf .pFalse) (.app (.var 1) (.var 0)))
  let hqp := CicS.Term.lam (.prf .pFalse)
    (.prfFalseElim (.prf (CicS.shift (CicS.shift p))) (.var 0))
  let eqPF := CicS.Term.propext (CicS.shift p) .pFalse hpq hqp
  let fBr := CicS.Term.lam (CicS.arrow (.prf p) .empty)
    (.emptyRec (.prf (CicS.shift p)) (.app (.proj1 (CicS.shift h)) eqPF))
  .app (.boolRec M tBr fBr (.fst d)) (.snd d)

theorem cicS_ren_elToPrf (ρ : Nat → Nat) (em p h : CicS.Term) :
    CicS.ren ρ (elToPrf em p h) = elToPrf (CicS.ren ρ em) (CicS.ren ρ p) (CicS.ren ρ h) := by
  simp only [elToPrf, CicS.ren, cicS_ren_arrow, cicS_ren_shift]; rfl

theorem cicS_subst_elToPrf (σ : Nat → CicS.Term) (em p h : CicS.Term) :
    CicS.subst σ (elToPrf em p h) = elToPrf (CicS.subst σ em) (CicS.subst σ p) (CicS.subst σ h) := by
  simp only [elToPrf, CicS.subst, cicS_subst_arrow, cicS_subst_shift]; rfl

theorem cicS_elToPrf_typed {Γ : CicS.Ctx} {em p h : CicS.Term}
    (hem : CicS.HasTypeS Γ em emAx)
    (hp : CicS.HasTypeS Γ p .prop)
    (hh : CicS.HasTypeS Γ h (elCicS p)) :
    CicS.HasTypeS Γ (elToPrf em p h) (.prf p) := by
  have hPrfP : CicS.HasTypeS Γ (.prf p) (.type 0) := .prf hp
  have hNegP : CicS.HasTypeS Γ (CicS.arrow (.prf p) .empty) (.type 0) := .pi hPrfP .empty
  have hd : CicS.HasTypeS Γ (.app em p) (cicDecTy 0 (.prf p)) := by
    have ha := CicS.HasTypeS.app .prop (cicS_decTy_typed (.prf (.var rfl))) hem hp
    dsimp only [CicS.subst0] at ha
    rw [cicS_subst_decTy] at ha; exact ha
  have hBodyTy : CicS.HasTypeS (.bool :: Γ)
      (.boolRec (.type 0) (CicS.shift (.prf p)) (CicS.arrow (CicS.shift (.prf p)) .empty) (.var 0))
      (.type 0) :=
    .boolRec (v := 1) .type (cicS_weaken hPrfP) (cicS_weaken hNegP) (.var rfl)
  have hFst : CicS.HasTypeS Γ (.fst (.app em p)) .bool := .fst .bool hBodyTy hd
  have hSnd : CicS.HasTypeS Γ (.snd (.app em p))
      (CicS.subst0 (.fst (.app em p))
        (.boolRec (.type 0) (CicS.shift (.prf p)) (CicS.arrow (CicS.shift (.prf p)) .empty) (.var 0))) :=
    .snd .bool hBodyTy hd
  let M := CicS.arrow
    (.boolRec (.type 0) (CicS.shift (.prf p)) (CicS.arrow (CicS.shift (.prf p)) .empty) (.var 0))
    (CicS.shift (.prf p))
  have hM : CicS.HasTypeS (.bool :: Γ) M (.type 0) :=
    .pi hBodyTy (cicS_weaken (cicS_weaken hPrfP))
  have hSubTrue : CicS.subst0 .btrue M =
      CicS.arrow (.boolRec (.type 0) (.prf p) (CicS.arrow (.prf p) .empty) .btrue) (.prf p) := by
    simp only [M, CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]; rfl
  have hSubFalse : CicS.subst0 .bfalse M =
      CicS.arrow (.boolRec (.type 0) (.prf p) (CicS.arrow (.prf p) .empty) .bfalse) (.prf p) := by
    simp only [M, CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]; rfl
  have hTBr0 : CicS.HasTypeS Γ (.lam (.prf p) (.var 0)) (CicS.arrow (.prf p) (.prf p)) :=
    .lam hPrfP (cicS_weaken hPrfP) (.var rfl)
  have hTConv : CicS.DefConvS Γ (CicS.arrow (.prf p) (.prf p)) (CicS.subst0 .btrue M) (.type 0) := by
    rw [hSubTrue]
    exact .cong_pi (.symm (.beta_bool_true (v := 1) .type hPrfP hNegP)) (.refl (cicS_weaken hPrfP))
  have hTBr : CicS.HasTypeS Γ (.lam (.prf p) (.var 0)) (CicS.subst0 .btrue M) :=
    .conv hTBr0 hTConv
  -- False branch
  have hFBr0 : CicS.HasTypeS Γ
      (.lam (CicS.arrow (.prf p) .empty)
        (.emptyRec (.prf (CicS.shift p))
          (.app (.proj1 (CicS.shift h))
            (.propext (CicS.shift p) .pFalse
              (.lam (.prf (CicS.shift p)) (.emptyRec (.prf .pFalse) (.app (.var 1) (.var 0))))
              (.lam (.prf .pFalse) (.prfFalseElim (.prf (CicS.shift (CicS.shift p))) (.var 0)))))))
      (CicS.arrow (CicS.arrow (.prf p) .empty) (.prf p)) := by
    apply CicS.HasTypeS.lam hNegP (cicS_weaken hPrfP)
    have hp1 : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ) (CicS.shift p) .prop := cicS_weaken hp
    have hPrf1 : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ) (.prf (CicS.shift p)) (.type 0) := .prf hp1
    have hVar0 : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ) (.var 0)
        (CicS.arrow (.prf (CicS.shift p)) .empty) := by
      have hv : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ) (.var 0)
          (CicS.shift (CicS.arrow (.prf p) .empty)) := .var rfl
      rw [cicS_shift_arrow] at hv; exact hv
    have hpq : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ)
        (.lam (.prf (CicS.shift p)) (.emptyRec (.prf .pFalse) (.app (.var 1) (.var 0))))
        (CicS.arrow (.prf (CicS.shift p)) (.prf .pFalse)) := by
      apply CicS.HasTypeS.lam hPrf1 (.prf .pFalse)
      have hv1 : CicS.HasTypeS (.prf (CicS.shift p) :: CicS.arrow (.prf p) .empty :: Γ) (.var 1)
          (CicS.arrow (.prf (CicS.shift (CicS.shift p))) .empty) := by
        have hv := cicS_weaken (B := .prf (CicS.shift p)) hVar0
        rw [cicS_shift_arrow] at hv; exact hv
      exact .emptyRec (.prf .pFalse) (.app (cicS_weaken hPrf1) .empty hv1 (.var rfl))
    have hqp : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ)
        (.lam (.prf .pFalse) (.prfFalseElim (.prf (CicS.shift (CicS.shift p))) (.var 0)))
        (CicS.arrow (.prf .pFalse) (.prf (CicS.shift p))) :=
      .lam (.prf .pFalse) (cicS_weaken hPrf1) (.prfFalseElim (cicS_weaken hPrf1) (.var rfl))
    have heqPF : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ)
        (.propext (CicS.shift p) .pFalse _ _) (.prf (.eq .prop (CicS.shift p) .pFalse)) :=
      .propext hp1 .pFalse hpq hqp
    have hh1 : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ) (CicS.shift h) (elCicS (CicS.shift p)) :=
      cicS_weaken hh
    have hProj : CicS.HasTypeS (CicS.arrow (.prf p) .empty :: Γ) (.proj1 (CicS.shift h))
        (.pi (.prf (.eq .prop (CicS.shift p) .pFalse)) .empty) :=
      .proj1 (.pi (.prf (.eq .prop hp1 .pFalse)) .empty) hh1
    exact .emptyRec hPrf1 (.app (.prf (.eq .prop hp1 .pFalse)) .empty hProj heqPF)
  have hFConv : CicS.DefConvS Γ
      (CicS.arrow (CicS.arrow (.prf p) .empty) (.prf p)) (CicS.subst0 .bfalse M) (.type 0) := by
    rw [hSubFalse]
    exact .cong_pi (.symm (.beta_bool_false (v := 1) .type hPrfP hNegP)) (.refl (cicS_weaken hPrfP))
  have hFBr : CicS.HasTypeS Γ _ (CicS.subst0 .bfalse M) := .conv hFBr0 hFConv
  have hRec := CicS.HasTypeS.boolRec hM hTBr hFBr hFst
  have hSubFst : CicS.subst0 (.fst (.app em p)) M =
      CicS.arrow
        (CicS.subst0 (.fst (.app em p))
          (.boolRec (.type 0) (CicS.shift (.prf p)) (CicS.arrow (CicS.shift (.prf p)) .empty) (.var 0)))
        (.prf p) := by
    dsimp only [M, CicS.subst0]; rw [cicS_subst_arrow, cicS_sub0_shift]
  rw [hSubFst] at hRec
  have hDomTy : CicS.HasTypeS Γ
      (CicS.subst0 (.fst (.app em p))
        (.boolRec (.type 0) (CicS.shift (.prf p)) (CicS.arrow (CicS.shift (.prf p)) .empty) (.var 0)))
      (.type 0) := by
    simp only [CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]
    exact .boolRec (v := 1) .type hPrfP hNegP hFst
  have hApp := CicS.HasTypeS.app hDomTy (cicS_weaken hPrfP) hRec hSnd
  rw [cicS_subst0_shift] at hApp; exact hApp

/-- `lem : (A : Type u) → DecTy u A` inside `CicS` using `em : emAx` and `choice`! -/
def mkLemTerm (em : CicS.Term) (u : Nat) (A : CicS.Term) : CicS.Term :=
  let d := CicS.Term.app em (.nonempty A)
  let M := CicS.arrow
    (.boolRec (.type 0) (CicS.shift (.prf (.nonempty A)))
      (CicS.arrow (CicS.shift (.prf (.nonempty A))) .empty) (.var 0))
    (CicS.shift (cicDecTy u A))
  let tBr := CicS.Term.lam (.prf (.nonempty A))
    (.pair .btrue (.choice (CicS.shift A) (.var 0)))
  let fBr := CicS.Term.lam (CicS.arrow (.prf (.nonempty A)) .empty)
    (.pair .bfalse (.lam (CicS.shift A)
      (.app (.var 1) (.nonemptyIntro (CicS.shift (CicS.shift A)) (.var 0)))))
  .app (.boolRec M tBr fBr (.fst d)) (.snd d)

theorem cicS_ren_mkLemTerm (ρ : Nat → Nat) (em : CicS.Term) (u : Nat) (A : CicS.Term) :
    CicS.ren ρ (mkLemTerm em u A) = mkLemTerm (CicS.ren ρ em) u (CicS.ren ρ A) := by
  simp only [mkLemTerm, CicS.ren, cicS_ren_arrow, cicS_ren_decTy, cicS_ren_shift]; rfl

theorem cicS_subst_mkLemTerm (σ : Nat → CicS.Term) (em : CicS.Term) (u : Nat) (A : CicS.Term) :
    CicS.subst σ (mkLemTerm em u A) = mkLemTerm (CicS.subst σ em) u (CicS.subst σ A) := by
  simp only [mkLemTerm, CicS.subst, cicS_subst_arrow, cicS_subst_decTy, cicS_subst_shift]; rfl

theorem cicS_mkLemTerm_typed {Γ : CicS.Ctx} {em A : CicS.Term} {u : Nat}
    (hem : CicS.HasTypeS Γ em emAx) (hA : CicS.HasTypeS Γ A (.type u)) :
    CicS.HasTypeS Γ (mkLemTerm em u A) (cicDecTy u A) := by
  have hNe : CicS.HasTypeS Γ (.nonempty A) .prop := .nonempty hA
  have hPrfNe : CicS.HasTypeS Γ (.prf (.nonempty A)) (.type 0) := .prf hNe
  have hNegNe : CicS.HasTypeS Γ (CicS.arrow (.prf (.nonempty A)) .empty) (.type 0) := .pi hPrfNe .empty
  have hDecA : CicS.HasTypeS Γ (cicDecTy u A) (.type u) := cicS_decTy_typed hA
  have hd : CicS.HasTypeS Γ (.app em (.nonempty A)) (cicDecTy 0 (.prf (.nonempty A))) := by
    have ha := CicS.HasTypeS.app .prop (cicS_decTy_typed (.prf (.var rfl))) hem hNe
    dsimp only [CicS.subst0] at ha; rw [cicS_subst_decTy] at ha; exact ha
  have hBodyTy : CicS.HasTypeS (.bool :: Γ)
      (.boolRec (.type 0) (CicS.shift (.prf (.nonempty A)))
        (CicS.arrow (CicS.shift (.prf (.nonempty A))) .empty) (.var 0))
      (.type 0) :=
    .boolRec (v := 1) .type (cicS_weaken hPrfNe) (cicS_weaken hNegNe) (.var rfl)
  have hFst : CicS.HasTypeS Γ (.fst (.app em (.nonempty A))) .bool := .fst .bool hBodyTy hd
  have hSnd : CicS.HasTypeS Γ (.snd (.app em (.nonempty A)))
      (CicS.subst0 (.fst (.app em (.nonempty A)))
        (.boolRec (.type 0) (CicS.shift (.prf (.nonempty A)))
          (CicS.arrow (CicS.shift (.prf (.nonempty A))) .empty) (.var 0))) :=
    .snd .bool hBodyTy hd
  let M := CicS.arrow
    (.boolRec (.type 0) (CicS.shift (.prf (.nonempty A)))
      (CicS.arrow (CicS.shift (.prf (.nonempty A))) .empty) (.var 0))
    (CicS.shift (cicDecTy u A))
  have hM : CicS.HasTypeS (.bool :: Γ) M (.type u) := by
    have hpi := CicS.HasTypeS.pi hBodyTy (cicS_weaken (cicS_weaken hDecA))
    rw [max_zero_l] at hpi; exact hpi
  have hSubTrue : CicS.subst0 .btrue M =
      CicS.arrow (.boolRec (.type 0) (.prf (.nonempty A)) (CicS.arrow (.prf (.nonempty A)) .empty) .btrue)
        (cicDecTy u A) := by
    simp only [M, CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]; rfl
  have hSubFalse : CicS.subst0 .bfalse M =
      CicS.arrow (.boolRec (.type 0) (.prf (.nonempty A)) (CicS.arrow (.prf (.nonempty A)) .empty) .bfalse)
        (cicDecTy u A) := by
    simp only [M, CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]; rfl
  -- True branch
  have hTBr0 : CicS.HasTypeS Γ
      (.lam (.prf (.nonempty A)) (.pair .btrue (.choice (CicS.shift A) (.var 0))))
      (CicS.arrow (.prf (.nonempty A)) (cicDecTy u A)) := by
    apply CicS.HasTypeS.lam hPrfNe (cicS_weaken hDecA)
    have hA1 : CicS.HasTypeS (.prf (.nonempty A) :: Γ) (CicS.shift A) (.type u) := cicS_weaken hA
    have hNeg1 : CicS.HasTypeS (.prf (.nonempty A) :: Γ) (CicS.arrow (CicS.shift A) .empty) (.type u) := by
      have hp := CicS.HasTypeS.pi hA1 .empty; rw [max_zero_r] at hp; exact hp
    have hBody1 : CicS.HasTypeS (.bool :: .prf (.nonempty A) :: Γ)
        (.boolRec (.type u) (CicS.shift (CicS.shift A))
          (CicS.arrow (CicS.shift (CicS.shift A)) .empty) (.var 0)) (.type u) :=
      .boolRec (v := u + 1) .type (cicS_weaken hA1) (cicS_weaken hNeg1) (.var rfl)
    have hCh : CicS.HasTypeS (.prf (.nonempty A) :: Γ) (.choice (CicS.shift A) (.var 0)) (CicS.shift A) :=
      .choice hA1 (.var rfl)
    have hConvT : CicS.DefConvS (.prf (.nonempty A) :: Γ) (CicS.shift A)
        (CicS.subst0 .btrue (.boolRec (.type u) (CicS.shift (CicS.shift A))
          (CicS.arrow (CicS.shift (CicS.shift A)) .empty) (.var 0))) (.type u) := by
      simp only [CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]
      exact .symm (.beta_bool_true (v := u + 1) .type hA1 hNeg1)
    have hPair := CicS.HasTypeS.pair .bool hBody1 .btrue (.conv hCh hConvT)
    rw [cicS_shift_decTy]; exact hPair
  have hTConv : CicS.DefConvS Γ (CicS.arrow (.prf (.nonempty A)) (cicDecTy u A))
      (CicS.subst0 .btrue M) (.type u) := by
    rw [hSubTrue]
    have hc := CicS.DefConvS.cong_pi (.symm (.beta_bool_true (v := 1) .type hPrfNe hNegNe)) (.refl (cicS_weaken hDecA))
    rw [max_zero_l] at hc; exact hc
  have hTBr := CicS.HasTypeS.conv hTBr0 hTConv
  -- False branch
  have hFBr0 : CicS.HasTypeS Γ
      (.lam (CicS.arrow (.prf (.nonempty A)) .empty)
        (.pair .bfalse (.lam (CicS.shift A)
          (.app (.var 1) (.nonemptyIntro (CicS.shift (CicS.shift A)) (.var 0))))))
      (CicS.arrow (CicS.arrow (.prf (.nonempty A)) .empty) (cicDecTy u A)) := by
    apply CicS.HasTypeS.lam hNegNe (cicS_weaken hDecA)
    have hA1 : CicS.HasTypeS (CicS.arrow (.prf (.nonempty A)) .empty :: Γ) (CicS.shift A) (.type u) := cicS_weaken hA
    have hNeg1 : CicS.HasTypeS (CicS.arrow (.prf (.nonempty A)) .empty :: Γ)
        (CicS.arrow (CicS.shift A) .empty) (.type u) := by
      have hp := CicS.HasTypeS.pi hA1 .empty; rw [max_zero_r] at hp; exact hp
    have hBody1 : CicS.HasTypeS (.bool :: CicS.arrow (.prf (.nonempty A)) .empty :: Γ)
        (.boolRec (.type u) (CicS.shift (CicS.shift A))
          (CicS.arrow (CicS.shift (CicS.shift A)) .empty) (.var 0)) (.type u) :=
      .boolRec (v := u + 1) .type (cicS_weaken hA1) (cicS_weaken hNeg1) (.var rfl)
    have hLamNeg : CicS.HasTypeS (CicS.arrow (.prf (.nonempty A)) .empty :: Γ)
        (.lam (CicS.shift A) (.app (.var 1) (.nonemptyIntro (CicS.shift (CicS.shift A)) (.var 0))))
        (CicS.arrow (CicS.shift A) .empty) := by
      apply CicS.HasTypeS.lam hA1 .empty
      have hA2 : CicS.HasTypeS (CicS.shift A :: CicS.arrow (.prf (.nonempty A)) .empty :: Γ)
          (CicS.shift (CicS.shift A)) (.type u) := cicS_weaken hA1
      have hVar1 : CicS.HasTypeS (CicS.shift A :: CicS.arrow (.prf (.nonempty A)) .empty :: Γ)
          (.var 1) (CicS.arrow (.prf (.nonempty (CicS.shift (CicS.shift A)))) .empty) := by
        have hv : CicS.HasTypeS (CicS.arrow (.prf (.nonempty A)) .empty :: Γ) (.var 0)
            (CicS.shift (CicS.arrow (.prf (.nonempty A)) .empty)) := .var rfl
        have hv2 := cicS_weaken (B := CicS.shift A) hv
        rw [cicS_shift_arrow, cicS_shift_arrow] at hv2; exact hv2
      exact .app (.prf (.nonempty hA2)) .empty hVar1 (.nonemptyIntro hA2 (.var rfl))
    have hConvF : CicS.DefConvS (CicS.arrow (.prf (.nonempty A)) .empty :: Γ)
        (CicS.arrow (CicS.shift A) .empty)
        (CicS.subst0 .bfalse (.boolRec (.type u) (CicS.shift (CicS.shift A))
          (CicS.arrow (CicS.shift (CicS.shift A)) .empty) (.var 0))) (.type u) := by
      simp only [CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]
      exact .symm (.beta_bool_false (v := u + 1) .type hA1 hNeg1)
    have hPair := CicS.HasTypeS.pair .bool hBody1 .bfalse (.conv hLamNeg hConvF)
    rw [cicS_shift_decTy]; exact hPair
  have hFConv : CicS.DefConvS Γ
      (CicS.arrow (CicS.arrow (.prf (.nonempty A)) .empty) (cicDecTy u A))
      (CicS.subst0 .bfalse M) (.type u) := by
    rw [hSubFalse]
    have hc := CicS.DefConvS.cong_pi (.symm (.beta_bool_false (v := 1) .type hPrfNe hNegNe)) (.refl (cicS_weaken hDecA))
    rw [max_zero_l] at hc; exact hc
  have hFBr := CicS.HasTypeS.conv hFBr0 hFConv
  have hRec := CicS.HasTypeS.boolRec hM hTBr hFBr hFst
  have hSubFst : CicS.subst0 (.fst (.app em (.nonempty A))) M =
      CicS.arrow
        (CicS.subst0 (.fst (.app em (.nonempty A)))
          (.boolRec (.type 0) (CicS.shift (.prf (.nonempty A)))
            (CicS.arrow (CicS.shift (.prf (.nonempty A))) .empty) (.var 0)))
        (cicDecTy u A) := by
    dsimp only [M, CicS.subst0]; rw [cicS_subst_arrow, cicS_sub0_shift]
  rw [hSubFst] at hRec
  have hDomTy : CicS.HasTypeS Γ
      (CicS.subst0 (.fst (.app em (.nonempty A)))
        (.boolRec (.type 0) (CicS.shift (.prf (.nonempty A)))
          (CicS.arrow (CicS.shift (.prf (.nonempty A))) .empty) (.var 0)))
      (.type 0) := by
    simp only [CicS.subst0, CicS.subst, cicS_subst_arrow, cicS_sub0_shift]
    exact .boolRec (v := 1) .type hPrfNe hNegNe hFst
  have hApp := CicS.HasTypeS.app hDomTy (cicS_weaken hDecA) hRec hSnd
  rw [cicS_subst0_shift] at hApp; exact hApp

/-- Homogeneous Kan filling `hcom A a b c p q : Path A b c` translated to `Eq.rec`. -/
def hcomTerm (A a b c p q : CicS.Term) : CicS.Term :=
  .eqRec A (.prf (.eq (CicS.shift A) (.var 0) (CicS.shift c))) a b p q

theorem cicS_ren_hcomTerm (ρ : Nat → Nat) (A a b c p q : CicS.Term) :
    CicS.ren ρ (hcomTerm A a b c p q) =
    hcomTerm (CicS.ren ρ A) (CicS.ren ρ a) (CicS.ren ρ b) (CicS.ren ρ c) (CicS.ren ρ p) (CicS.ren ρ q) := by
  dsimp only [hcomTerm, CicS.ren]; rw [cicS_ren_shift, cicS_ren_shift]; rfl

theorem cicS_subst_hcomTerm (σ : Nat → CicS.Term) (A a b c p q : CicS.Term) :
    CicS.subst σ (hcomTerm A a b c p q) =
    hcomTerm (CicS.subst σ A) (CicS.subst σ a) (CicS.subst σ b) (CicS.subst σ c) (CicS.subst σ p) (CicS.subst σ q) := by
  dsimp only [hcomTerm, CicS.subst]; rw [cicS_subst_shift, cicS_subst_shift]; rfl

theorem cicS_hcomTerm_typed {Γ : CicS.Ctx} {A a b c p q : CicS.Term} {u : Nat}
    (hA : CicS.HasTypeS Γ A (.type u))
    (ha : CicS.HasTypeS Γ a A) (hb : CicS.HasTypeS Γ b A) (hc : CicS.HasTypeS Γ c A)
    (hp : CicS.HasTypeS Γ p (.prf (.eq A a b)))
    (hq : CicS.HasTypeS Γ q (.prf (.eq A a c))) :
    CicS.HasTypeS Γ (hcomTerm A a b c p q) (.prf (.eq A b c)) := by
  have hP : CicS.HasTypeS (A :: Γ) (.prf (.eq (CicS.shift A) (.var 0) (CicS.shift c))) (.type 0) :=
    .prf (.eq (cicS_weaken hA) (.var rfl) (cicS_weaken hc))
  have hq' : CicS.HasTypeS Γ q (CicS.subst0 a (.prf (.eq (CicS.shift A) (.var 0) (CicS.shift c)))) := by
    dsimp only [CicS.subst0, CicS.subst]; rw [cicS_sub0_shift, cicS_sub0_shift]; exact hq
  have hr := CicS.HasTypeS.eqRec hA hP ha hb hp hq'
  dsimp only [CicS.subst0, CicS.subst] at hr; rw [cicS_sub0_shift, cicS_sub0_shift] at hr
  exact hr

/-- Wrapping a `CcttHSet` quotient-respect proof (`elCicS (R x y) → eq B (f x) (f y)`)
    into `CicS.quotRespTy A R B f` (`prf (R x y) → eq B (f x) (f y)`). -/
def wrapResp (A R resp : CicS.Term) : CicS.Term :=
  .lam A (.lam (CicS.shift A)
    (.lam (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)))
      (.app (.app (.app (CicS.shift (CicS.shift (CicS.shift resp))) (.var 2)) (.var 1))
        (prfToEl (.app (.app (CicS.shift (CicS.shift (CicS.shift R))) (.var 2)) (.var 1)) (.var 0)))))

theorem cicS_ren_wrapResp (ρ : Nat → Nat) (A R resp : CicS.Term) :
    CicS.ren ρ (wrapResp A R resp) =
    wrapResp (CicS.ren ρ A) (CicS.ren ρ R) (CicS.ren ρ resp) := by
  dsimp only [wrapResp, CicS.ren]
  rw [cicS_ren_prfToEl]
  dsimp only [CicS.ren]
  rw [cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift]
  rfl

theorem cicS_subst_wrapResp (σ : Nat → CicS.Term) (A R resp : CicS.Term) :
    CicS.subst σ (wrapResp A R resp) =
    wrapResp (CicS.subst σ A) (CicS.subst σ R) (CicS.subst σ resp) := by
  dsimp only [wrapResp, CicS.subst]
  rw [cicS_subst_prfToEl]
  dsimp only [CicS.subst]
  rw [cicS_subst_shift, cicS_subst_shift, cicS_subst_shift, cicS_subst_shift,
      cicS_subst_shift, cicS_subst_shift, cicS_subst_shift, cicS_subst_shift,
      cicS_subst_shift]
  rfl

def hQuotRespCic (A R B f : CicS.Term) : CicS.Term :=
  .pi A (.pi (CicS.shift A)
    (.pi (elCicS (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)))
      (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B)))
        (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 2))
        (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 1))))))

theorem cicS_wrapResp_typed {Γ : CicS.Ctx} {A R B f resp : CicS.Term} {u v : Nat}
    (hA : CicS.HasTypeS Γ A (.type u))
    (hR : CicS.HasTypeS Γ R (CicS.relTy A))
    (hB : CicS.HasTypeS Γ B (.type v))
    (hf : CicS.HasTypeS Γ f (CicS.arrow A B))
    (hresp : CicS.HasTypeS Γ resp (hQuotRespCic A R B f)) :
    CicS.HasTypeS Γ (wrapResp A R resp) (CicS.quotRespTy A R B f) := by
  have hA1 : CicS.HasTypeS (A :: Γ) (CicS.shift A) (.type u) := cicS_weaken hA
  have hA2 : CicS.HasTypeS (CicS.shift A :: A :: Γ) (CicS.shift (CicS.shift A)) (.type u) := cicS_weaken hA1
  have hR1 : CicS.HasTypeS (A :: Γ) (CicS.shift R) (CicS.relTy (CicS.shift A)) := by
    have hr := cicS_weaken (B := A) hR; rw [cicS_shift_relTy] at hr; exact hr
  have hR2 : CicS.HasTypeS (CicS.shift A :: A :: Γ) (CicS.shift (CicS.shift R))
      (CicS.relTy (CicS.shift (CicS.shift A))) := by
    have hr := cicS_weaken (B := CicS.shift A) hR1; rw [cicS_shift_relTy] at hr; exact hr
  have hRapp2 : CicS.HasTypeS (CicS.shift A :: A :: Γ)
      (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) .prop := by
    have ha1 := CicS.HasTypeS.app hA2 (.pi (cicS_weaken hA2) .prop) hR2 (.var (x := 1) rfl)
    dsimp only [CicS.subst0, CicS.subst] at ha1; rw [cicS_sub0_shift] at ha1
    exact .app hA2 .prop ha1 (.var (x := 0) rfl)
  have hB1 : CicS.HasTypeS (A :: Γ) (CicS.shift B) (.type v) := cicS_weaken hB
  have hB2 : CicS.HasTypeS (CicS.shift A :: A :: Γ) (CicS.shift (CicS.shift B)) (.type v) := cicS_weaken hB1
  have hB3 : CicS.HasTypeS (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ)
      (CicS.shift (CicS.shift (CicS.shift B))) (.type v) := cicS_weaken hB2
  have hf1 : CicS.HasTypeS (A :: Γ) (CicS.shift f) (CicS.arrow (CicS.shift A) (CicS.shift B)) := by
    have h := cicS_weaken (B := A) hf; rw [cicS_shift_arrow] at h; exact h
  have hf2 : CicS.HasTypeS (CicS.shift A :: A :: Γ) (CicS.shift (CicS.shift f))
      (CicS.arrow (CicS.shift (CicS.shift A)) (CicS.shift (CicS.shift B))) := by
    have h := cicS_weaken (B := CicS.shift A) hf1; rw [cicS_shift_arrow] at h; exact h
  have hf3 : CicS.HasTypeS (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ)
      (CicS.shift (CicS.shift (CicS.shift f)))
      (CicS.arrow (CicS.shift (CicS.shift (CicS.shift A))) (CicS.shift (CicS.shift (CicS.shift B)))) := by
    have h := cicS_weaken (B := .prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0))) hf2
    rw [cicS_shift_arrow] at h; exact h
  have hA3 : CicS.HasTypeS (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ)
      (CicS.shift (CicS.shift (CicS.shift A))) (.type u) := cicS_weaken hA2
  have hRapp3 : CicS.HasTypeS (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ)
      (.app (.app (CicS.shift (CicS.shift (CicS.shift R))) (.var 2)) (.var 1)) .prop :=
    cicS_weaken hRapp2
  have hEq3 : CicS.HasTypeS (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ)
      (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B)))
        (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 2))
        (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 1)))) (.type 0) := by
    have hfx := CicS.HasTypeS.app hA3 (cicS_weaken hB3) hf3 (.var (x := 2) rfl)
    rw [cicS_subst0_shift] at hfx
    have hfy := CicS.HasTypeS.app hA3 (cicS_weaken hB3) hf3 (.var (x := 1) rfl)
    rw [cicS_subst0_shift] at hfy
    exact .prf (.eq hB3 hfx hfy)
  -- Type the 3 lambdas
  have hTy2 : CicS.HasTypeS (CicS.shift A :: A :: Γ)
      (.pi (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)))
        (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B)))
          (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 2))
          (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 1))))) (.type 0) :=
    .pi (.prf hRapp2) hEq3
  have hTy1 : CicS.HasTypeS (A :: Γ)
      (.pi (CicS.shift A)
        (.pi (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)))
          (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B)))
            (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 2))
            (.app (CicS.shift (CicS.shift (CicS.shift f))) (.var 1)))))) (.type u) := by
    have hp := CicS.HasTypeS.pi hA1 hTy2; rw [max_zero_r] at hp; exact hp
  apply CicS.HasTypeS.lam hA hTy1
  apply CicS.HasTypeS.lam hA1 hTy2
  apply CicS.HasTypeS.lam (.prf hRapp2) hEq3
  -- Inside the 3rd lambda: weaken `resp` 3 times and apply to `var 2`, `var 1`, `prfToEl ... (var 0)`
  have hresp3 : CicS.HasTypeS (.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ)
      (CicS.shift (CicS.shift (CicS.shift resp)))
      (hQuotRespCic (CicS.shift (CicS.shift (CicS.shift A))) (CicS.shift (CicS.shift (CicS.shift R)))
        (CicS.shift (CicS.shift (CicS.shift B))) (CicS.shift (CicS.shift (CicS.shift f)))) := by
    have hshift : ∀ A R B f,
        CicS.shift (hQuotRespCic A R B f) =
        hQuotRespCic (CicS.shift A) (CicS.shift R) (CicS.shift B) (CicS.shift f) := by
      intro A R B f
      change CicS.ren (· + 1) (hQuotRespCic A R B f) = _
      simp only [hQuotRespCic, elCicS, CicS.ren, cicS_ren_shift]; rfl
    have h1 := cicS_weaken (B := A) hresp; rw [hshift] at h1
    have h2 := cicS_weaken (B := CicS.shift A) h1; rw [hshift] at h2
    have h3 := cicS_weaken (B := .prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0))) h2
    rw [hshift] at h3; exact h3
  -- Apply `hresp3` to `var 2`, `var 1`, `prfToEl`
  let Γ₃ := CicS.Term.prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0)) :: CicS.shift A :: A :: Γ
  let A3 := CicS.shift (CicS.shift (CicS.shift A))
  let R3 := CicS.shift (CicS.shift (CicS.shift R))
  let B3 := CicS.shift (CicS.shift (CicS.shift B))
  let f3 := CicS.shift (CicS.shift (CicS.shift f))
  have hR3 : CicS.HasTypeS Γ₃ R3 (CicS.relTy A3) := by
    have h := cicS_weaken (B := .prf (.app (.app (CicS.shift (CicS.shift R)) (.var 1)) (.var 0))) hR2
    rw [cicS_shift_relTy] at h; exact h
  have hA3_1 : CicS.HasTypeS (A3 :: Γ₃) (CicS.shift A3) (.type u) := cicS_weaken hA3
  have hA3_2 : CicS.HasTypeS (CicS.shift A3 :: A3 :: Γ₃) (CicS.shift (CicS.shift A3)) (.type u) := cicS_weaken hA3_1
  have hR3_2 : CicS.HasTypeS (CicS.shift A3 :: A3 :: Γ₃) (CicS.shift (CicS.shift R3))
      (CicS.relTy (CicS.shift (CicS.shift A3))) := by
    have h1 := cicS_weaken (B := A3) hR3; rw [cicS_shift_relTy] at h1
    have h2 := cicS_weaken (B := CicS.shift A3) h1; rw [cicS_shift_relTy] at h2; exact h2
  have hR3_app : CicS.HasTypeS (CicS.shift A3 :: A3 :: Γ₃)
      (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)) .prop := by
    have ha1 := CicS.HasTypeS.app hA3_2 (.pi (cicS_weaken hA3_2) .prop) hR3_2 (.var (x := 1) rfl)
    dsimp only [CicS.subst0, CicS.subst] at ha1; rw [cicS_sub0_shift] at ha1
    exact .app hA3_2 .prop ha1 (.var (x := 0) rfl)
  have hB3_3 : CicS.HasTypeS (elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)) :: CicS.shift A3 :: A3 :: Γ₃)
      (CicS.shift (CicS.shift (CicS.shift B3))) (.type v) :=
    cicS_weaken (cicS_weaken (cicS_weaken hB3))
  have hf3_3 : CicS.HasTypeS (elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)) :: CicS.shift A3 :: A3 :: Γ₃)
      (CicS.shift (CicS.shift (CicS.shift f3)))
      (CicS.arrow (CicS.shift (CicS.shift (CicS.shift A3))) (CicS.shift (CicS.shift (CicS.shift B3)))) := by
    have h1 := cicS_weaken (B := A3) hf3; rw [cicS_shift_arrow] at h1
    have h2 := cicS_weaken (B := CicS.shift A3) h1; rw [cicS_shift_arrow] at h2
    have h3 := cicS_weaken (B := elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0))) h2
    rw [cicS_shift_arrow] at h3; exact h3
  have hA3_3 : CicS.HasTypeS (elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)) :: CicS.shift A3 :: A3 :: Γ₃)
      (CicS.shift (CicS.shift (CicS.shift A3))) (.type u) := cicS_weaken hA3_2
  have hEq3_3 : CicS.HasTypeS (elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)) :: CicS.shift A3 :: A3 :: Γ₃)
      (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B3)))
        (.app (CicS.shift (CicS.shift (CicS.shift f3))) (.var 2))
        (.app (CicS.shift (CicS.shift (CicS.shift f3))) (.var 1)))) (.type 0) := by
    have hfx := CicS.HasTypeS.app hA3_3 (cicS_weaken hB3_3) hf3_3 (.var (x := 2) rfl)
    rw [cicS_subst0_shift] at hfx
    have hfy := CicS.HasTypeS.app hA3_3 (cicS_weaken hB3_3) hf3_3 (.var (x := 1) rfl)
    rw [cicS_subst0_shift] at hfy
    exact .prf (.eq hB3_3 hfx hfy)
  have hPi2 : CicS.HasTypeS (CicS.shift A3 :: A3 :: Γ₃)
      (.pi (elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)))
        (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B3)))
          (.app (CicS.shift (CicS.shift (CicS.shift f3))) (.var 2))
          (.app (CicS.shift (CicS.shift (CicS.shift f3))) (.var 1))))) (.type 0) :=
    .pi (cicS_elCicS_typed hR3_app) hEq3_3
  have hPi1 : CicS.HasTypeS (A3 :: Γ₃)
      (.pi (CicS.shift A3)
        (.pi (elCicS (.app (.app (CicS.shift (CicS.shift R3)) (.var 1)) (.var 0)))
          (.prf (.eq (CicS.shift (CicS.shift (CicS.shift B3)))
            (.app (CicS.shift (CicS.shift (CicS.shift f3))) (.var 2))
            (.app (CicS.shift (CicS.shift (CicS.shift f3))) (.var 1)))))) (.type u) := by
    have hp := CicS.HasTypeS.pi hA3_1 hPi2; rw [max_zero_r] at hp; exact hp
  have hApp1 := CicS.HasTypeS.app hA3 hPi1 hresp3 (.var (x := 2) rfl)
  simp only [CicS.subst0, CicS.subst, cicS_subst_elCicS, cicS_subst_shift, cicS_sub0_shift] at hApp1
  -- Apply to `var 1`
  have hPi2' : CicS.HasTypeS (A3 :: Γ₃)
      (.pi (elCicS (.app (.app (CicS.shift R3) (.var 3)) (.var 0)))
        (.prf (.eq (CicS.shift (CicS.shift B3))
          (.app (CicS.shift (CicS.shift f3)) (.var 4))
          (.app (CicS.shift (CicS.shift f3)) (.var 1))))) (.type 0) := by
    have hR3_1 : CicS.HasTypeS (A3 :: Γ₃) (CicS.shift R3) (CicS.relTy (CicS.shift A3)) := by
      have h := cicS_weaken (B := A3) hR3; rw [cicS_shift_relTy] at h; exact h
    have hRapp' : CicS.HasTypeS (A3 :: Γ₃) (.app (.app (CicS.shift R3) (.var 3)) (.var 0)) .prop := by
      have ha1 := CicS.HasTypeS.app hA3_1 (.pi (cicS_weaken hA3_1) .prop) hR3_1 (.var (x := 3) rfl)
      dsimp only [CicS.subst0, CicS.subst] at ha1; rw [cicS_sub0_shift] at ha1
      exact .app hA3_1 .prop ha1 (.var (x := 0) rfl)
    have hB3_2 : CicS.HasTypeS (elCicS (.app (.app (CicS.shift R3) (.var 3)) (.var 0)) :: A3 :: Γ₃)
        (CicS.shift (CicS.shift B3)) (.type v) := cicS_weaken (cicS_weaken hB3)
    have hf3_2 : CicS.HasTypeS (elCicS (.app (.app (CicS.shift R3) (.var 3)) (.var 0)) :: A3 :: Γ₃)
        (CicS.shift (CicS.shift f3))
        (CicS.arrow (CicS.shift (CicS.shift A3)) (CicS.shift (CicS.shift B3))) := by
      have h1 := cicS_weaken (B := A3) hf3; rw [cicS_shift_arrow] at h1
      have h2 := cicS_weaken (B := elCicS (.app (.app (CicS.shift R3) (.var 3)) (.var 0))) h1
      rw [cicS_shift_arrow] at h2; exact h2
    have hA3_2' : CicS.HasTypeS (elCicS (.app (.app (CicS.shift R3) (.var 3)) (.var 0)) :: A3 :: Γ₃)
        (CicS.shift (CicS.shift A3)) (.type u) := cicS_weaken hA3_1
    have hfx := CicS.HasTypeS.app hA3_2' (cicS_weaken hB3_2) hf3_2 (.var (x := 4) rfl)
    rw [cicS_subst0_shift] at hfx
    have hfy := CicS.HasTypeS.app hA3_2' (cicS_weaken hB3_2) hf3_2 (.var (x := 1) rfl)
    rw [cicS_subst0_shift] at hfy
    exact .pi (cicS_elCicS_typed hRapp') (.prf (.eq hB3_2 hfx hfy))
  have hApp2 := CicS.HasTypeS.app hA3 hPi2' hApp1 (.var (x := 1) rfl)
  simp only [CicS.subst0, CicS.subst, cicS_subst_elCicS, cicS_subst_shift, cicS_sub0_shift] at hApp2
  -- Apply to `prfToEl ... (var 0)`
  have hPrfEl : CicS.HasTypeS Γ₃ (prfToEl (.app (.app R3 (.var 2)) (.var 1)) (.var 0))
      (elCicS (.app (.app R3 (.var 2)) (.var 1))) :=
    cicS_prfToEl_typed hRapp3 (.var (x := 0) rfl)
  have hApp3 := CicS.HasTypeS.app (cicS_elCicS_typed hRapp3) (cicS_weaken hEq3) hApp2 hPrfEl
  rw [cicS_subst0_shift] at hApp3; exact hApp3

/-- `hsetWitness A` translated into `CicS` (typed via `cicS_uip`). -/
def hsetWitTerm (A : CicS.Term) : CicS.Term :=
  .lam A (.lam (CicS.shift A)
    (.lam (.prf (.eq (CicS.shift (CicS.shift A)) (.var 1) (.var 0)))
      (.lam (.prf (.eq (CicS.shift (CicS.shift (CicS.shift A))) (.var 2) (.var 1)))
        (.refl (.prf (.eq (CicS.shift (CicS.shift (CicS.shift (CicS.shift A)))) (.var 3) (.var 2)))
          (.var 1)))))

def cicIsSet (A : CicS.Term) : CicS.Term :=
  .pi A (.pi (CicS.shift A)
    (.pi (.prf (.eq (CicS.shift (CicS.shift A)) (.var 1) (.var 0)))
      (.pi (.prf (.eq (CicS.shift (CicS.shift (CicS.shift A))) (.var 2) (.var 1)))
        (.prf (.eq (.prf (.eq (CicS.shift (CicS.shift (CicS.shift (CicS.shift A)))) (.var 3) (.var 2)))
          (.var 1) (.var 0))))))

theorem cicS_ren_hsetWitTerm (ρ : Nat → Nat) (A : CicS.Term) :
    CicS.ren ρ (hsetWitTerm A) = hsetWitTerm (CicS.ren ρ A) := by
  dsimp only [hsetWitTerm, CicS.ren]
  rw [cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift, cicS_ren_shift, cicS_ren_shift, cicS_ren_shift,
      cicS_ren_shift, cicS_ren_shift]
  rfl

theorem cicS_subst_hsetWitTerm (σ : Nat → CicS.Term) (A : CicS.Term) :
    CicS.subst σ (hsetWitTerm A) = hsetWitTerm (CicS.subst σ A) := by
  dsimp only [hsetWitTerm, CicS.subst]
  rw [cicS_subst_shift, cicS_subst_shift, cicS_subst_shift, cicS_subst_shift,
      cicS_subst_shift, cicS_subst_shift, cicS_subst_shift, cicS_subst_shift,
      cicS_subst_shift, cicS_subst_shift]
  rfl

theorem cicS_hsetWitTerm_typed {Γ : CicS.Ctx} {A : CicS.Term} {u : Nat} (hA : CicS.HasTypeS Γ A (.type u)) :
    CicS.HasTypeS Γ (hsetWitTerm A) (cicIsSet A) := by
  have hA1 := cicS_weaken (B := A) hA
  have hA2 := cicS_weaken (B := CicS.shift A) hA1
  have hEq2 : CicS.HasTypeS (CicS.shift A :: A :: Γ)
      (.prf (.eq (CicS.shift (CicS.shift A)) (.var 1) (.var 0))) (.type 0) :=
    .prf (.eq hA2 (.var rfl) (.var rfl))
  let Γ₃ := CicS.Term.prf (.eq (CicS.shift (CicS.shift A)) (.var 1) (.var 0)) :: CicS.shift A :: A :: Γ
  have hA3 : CicS.HasTypeS Γ₃ (CicS.shift (CicS.shift (CicS.shift A))) (.type u) := cicS_weaken hA2
  have hEq3 : CicS.HasTypeS Γ₃
      (.prf (.eq (CicS.shift (CicS.shift (CicS.shift A))) (.var 2) (.var 1))) (.type 0) :=
    .prf (.eq hA3 (.var rfl) (.var rfl))
  let Γ₄ := CicS.Term.prf (.eq (CicS.shift (CicS.shift (CicS.shift A))) (.var 2) (.var 1)) :: Γ₃
  have hA4 : CicS.HasTypeS Γ₄ (CicS.shift (CicS.shift (CicS.shift (CicS.shift A)))) (.type u) := cicS_weaken hA3
  have hEq4 : CicS.HasTypeS Γ₄
      (.prf (.eq (CicS.shift (CicS.shift (CicS.shift (CicS.shift A)))) (.var 3) (.var 2))) (.type 0) :=
    .prf (.eq hA4 (.var rfl) (.var rfl))
  have hEqEq4 : CicS.HasTypeS Γ₄
      (.prf (.eq (.prf (.eq (CicS.shift (CicS.shift (CicS.shift (CicS.shift A)))) (.var 3) (.var 2)))
        (.var 1) (.var 0))) (.type 0) :=
    .prf (.eq hEq4 (.var rfl) (.var rfl))
  have hPi3 := CicS.HasTypeS.pi hEq3 hEqEq4
  have hPi2 := CicS.HasTypeS.pi hEq2 hPi3
  have hPi1 := CicS.HasTypeS.pi hA1 hPi2
  apply CicS.HasTypeS.lam hA hPi1
  apply CicS.HasTypeS.lam hA1 hPi2
  apply CicS.HasTypeS.lam hEq2 hPi3
  apply CicS.HasTypeS.lam hEq3 hEqEq4
  exact cicS_uip hA4 (.var rfl) (.var rfl) (.var rfl) (.var rfl)

/-- `truncIsProp A` translated into `CicS` (typed via `cicS_prop_uip`). -/
def truncIsPropTerm (A : CicS.Term) : CicS.Term :=
  .lam (.prf (.nonempty A))
    (.lam (.prf (.nonempty (CicS.shift A)))
      (.refl (.prf (.nonempty (CicS.shift (CicS.shift A)))) (.var 1)))

def cicIsProp (B : CicS.Term) : CicS.Term :=
  .pi B (.pi (CicS.shift B) (.prf (.eq (CicS.shift (CicS.shift B)) (.var 1) (.var 0))))

theorem cicS_ren_truncIsPropTerm (ρ : Nat → Nat) (A : CicS.Term) :
    CicS.ren ρ (truncIsPropTerm A) = truncIsPropTerm (CicS.ren ρ A) := by
  dsimp only [truncIsPropTerm, CicS.ren]
  rw [cicS_ren_shift, cicS_ren_shift, cicS_ren_shift]; rfl

theorem cicS_subst_truncIsPropTerm (σ : Nat → CicS.Term) (A : CicS.Term) :
    CicS.subst σ (truncIsPropTerm A) = truncIsPropTerm (CicS.subst σ A) := by
  dsimp only [truncIsPropTerm, CicS.subst]
  rw [cicS_subst_shift, cicS_subst_shift, cicS_subst_shift]; rfl

theorem cicS_truncIsPropTerm_typed {Γ : CicS.Ctx} {A : CicS.Term} {u : Nat} (hA : CicS.HasTypeS Γ A (.type u)) :
    CicS.HasTypeS Γ (truncIsPropTerm A) (cicIsProp (.prf (.nonempty A))) := by
  have hT0 : CicS.HasTypeS Γ (.prf (.nonempty A)) (.type 0) := .prf (.nonempty hA)
  have hT1 := cicS_weaken (B := .prf (.nonempty A)) hT0
  have hT2 := cicS_weaken (B := .prf (.nonempty (CicS.shift A))) hT1
  have hEq2 : CicS.HasTypeS (.prf (.nonempty (CicS.shift A)) :: .prf (.nonempty A) :: Γ)
      (.prf (.eq (.prf (.nonempty (CicS.shift (CicS.shift A)))) (.var 1) (.var 0))) (.type 0) :=
    .prf (.eq hT2 (.var rfl) (.var rfl))
  apply CicS.HasTypeS.lam hT0 (.pi hT1 hEq2)
  apply CicS.HasTypeS.lam hT1 hEq2
  exact cicS_prop_uip (.nonempty (cicS_weaken (cicS_weaken hA))) (.var rfl) (.var rfl)

/-- `ac A B h` translated into `CicS` via `Classical.choice`! -/
def acTerm (A B h : CicS.Term) : CicS.Term :=
  .nonemptyIntro (.pi A B) (.lam A (.choice B (.app (CicS.shift h) (.var 0))))

theorem cicS_ren_acTerm (ρ : Nat → Nat) (A B h : CicS.Term) :
    CicS.ren ρ (acTerm A B h) =
    acTerm (CicS.ren ρ A) (CicS.ren (CicS.liftRen ρ) B) (CicS.ren ρ h) := by
  dsimp only [acTerm, CicS.ren]; rw [cicS_ren_shift]; rfl

theorem cicS_subst_acTerm (σ : Nat → CicS.Term) (A B h : CicS.Term) :
    CicS.subst σ (acTerm A B h) =
    acTerm (CicS.subst σ A) (CicS.subst (CicS.liftSub σ) B) (CicS.subst σ h) := by
  dsimp only [acTerm, CicS.subst]; rw [cicS_subst_shift]; rfl

theorem cicS_acTerm_typed {Γ : CicS.Ctx} {A B h : CicS.Term} {u v : Nat}
    (hA : CicS.HasTypeS Γ A (.type u))
    (hB : CicS.HasTypeS (A :: Γ) B (.type v))
    (hh : CicS.HasTypeS Γ h (.pi A (.prf (.nonempty B)))) :
    CicS.HasTypeS Γ (acTerm A B h) (.prf (.nonempty (.pi A B))) := by
  have hh1 : CicS.HasTypeS (A :: Γ) (CicS.shift h)
      (.pi (CicS.shift A) (.prf (.nonempty (CicS.ren (CicS.liftRen (· + 1)) B)))) :=
    cicS_weaken hh
  have hA1 := cicS_weaken (B := A) hA
  have hB1 : CicS.HasTypeS (CicS.shift A :: A :: Γ)
      (.prf (.nonempty (CicS.ren (CicS.liftRen (· + 1)) B))) (.type 0) :=
    .prf (.nonempty (cicS_ren (cicSRenOk_cons (cicSRenOk_shift Γ A) A) hB))
  have hApp := CicS.HasTypeS.app hA1 hB1 hh1 (.var (x := 0) rfl)
  dsimp only [CicS.subst0, CicS.subst] at hApp
  rw [cicS_sub0_var0_liftShift] at hApp
  exact .nonemptyIntro (.pi hA hB) (.lam hA hB (.choice hB hApp))

/-! ## Part 2: The hSet-Guarded Cubical Fragment `CcttHSet` (Stratum `L + S_hSet`) -/

namespace CcttHSet

inductive HTerm : Type where
  | var         : Nat → HTerm
  | type        : Nat → HTerm
  -- Strict propositions `Ω` / `El` (derived via `rec1` + `empty` + `η_⊥`)
  | omega       : HTerm
  | otrue       : HTerm
  | ofalse      : HTerm
  | empty       : HTerm
  | emptyRec    : HTerm → HTerm → HTerm
  -- Algebraic types
  | unit        : HTerm
  | unitTT      : HTerm
  | bool        : HTerm
  | btrue       : HTerm
  | bfalse      : HTerm
  | boolRec     : HTerm → HTerm → HTerm → HTerm → HTerm
  | nat         : HTerm
  | nzero       : HTerm
  | nsucc       : HTerm → HTerm
  | natRec      : HTerm → HTerm → HTerm → HTerm → HTerm
  -- Pi, Sigma, 1-field eta record
  | pi          : HTerm → HTerm → HTerm
  | lam         : HTerm → HTerm → HTerm
  | app         : HTerm → HTerm → HTerm
  | sigma       : HTerm → HTerm → HTerm
  | pair        : HTerm → HTerm → HTerm
  | fst         : HTerm → HTerm
  | snd         : HTerm → HTerm
  | rec1        : HTerm → HTerm
  | mkRec1      : HTerm → HTerm
  | proj1       : HTerm → HTerm
  -- Cubical paths, Kan `coe`/`hcom` on hSets, and `IsSet` witness
  | path        : HTerm → HTerm → HTerm → HTerm
  | refl        : HTerm → HTerm → HTerm
  | coe         : HTerm → HTerm → HTerm → HTerm → HTerm → HTerm → HTerm
  | hcom        : HTerm → HTerm → HTerm → HTerm → HTerm → HTerm → HTerm
  | hsetWitness : HTerm → HTerm
  -- Propositional truncation `∥A∥₁`
  | trunc       : HTerm → HTerm
  | truncIn     : HTerm → HTerm → HTerm
  | truncIsProp : HTerm → HTerm
  | truncElim   : HTerm → HTerm → HTerm → HTerm → HTerm → HTerm
  -- 0-truncated HIT set quotients
  | quot        : HTerm → HTerm → HTerm
  | qMk         : HTerm → HTerm → HTerm → HTerm
  | qLift       : HTerm → HTerm → HTerm → HTerm → HTerm → HTerm → HTerm
  | qSound      : HTerm → HTerm → HTerm → HTerm → HTerm → HTerm
  -- Classical axioms: `lem` on hProps and `ac` on hSets
  | lem         : Nat → HTerm → HTerm → HTerm
  | ac          : HTerm → HTerm → HTerm → HTerm
deriving DecidableEq

abbrev HCtx := List HTerm

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : HTerm → HTerm
  | .var x => .var (ρ x)
  | .type u => .type u
  | .omega => .omega
  | .otrue => .otrue
  | .ofalse => .ofalse
  | .empty => .empty
  | .emptyRec C e => .emptyRec (ren ρ C) (ren ρ e)
  | .unit => .unit
  | .unitTT => .unitTT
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
  | .coe A P a b p u =>
      .coe (ren ρ A) (ren (liftRen ρ) P) (ren ρ a) (ren ρ b) (ren ρ p) (ren ρ u)
  | .hcom A a b c p q =>
      .hcom (ren ρ A) (ren ρ a) (ren ρ b) (ren ρ c) (ren ρ p) (ren ρ q)
  | .hsetWitness A => .hsetWitness (ren ρ A)
  | .trunc A => .trunc (ren ρ A)
  | .truncIn A a => .truncIn (ren ρ A) (ren ρ a)
  | .truncIsProp A => .truncIsProp (ren ρ A)
  | .truncElim A B w f t => .truncElim (ren ρ A) (ren ρ B) (ren ρ w) (ren ρ f) (ren ρ t)
  | .quot A R => .quot (ren ρ A) (ren ρ R)
  | .qMk A R a => .qMk (ren ρ A) (ren ρ R) (ren ρ a)
  | .qLift A R B f resp q =>
      .qLift (ren ρ A) (ren ρ R) (ren ρ B) (ren ρ f) (ren ρ resp) (ren ρ q)
  | .qSound A R a b h => .qSound (ren ρ A) (ren ρ R) (ren ρ a) (ren ρ b) (ren ρ h)
  | .lem u A w => .lem u (ren ρ A) (ren ρ w)
  | .ac A B h => .ac (ren ρ A) (ren (liftRen ρ) B) (ren ρ h)

def shift (t : HTerm) : HTerm := ren (· + 1) t

def liftSub (σ : Nat → HTerm) : Nat → HTerm
  | 0     => .var 0
  | n + 1 => shift (σ n)

def subst (σ : Nat → HTerm) : HTerm → HTerm
  | .var x => σ x
  | .type u => .type u
  | .omega => .omega
  | .otrue => .otrue
  | .ofalse => .ofalse
  | .empty => .empty
  | .emptyRec C e => .emptyRec (subst σ C) (subst σ e)
  | .unit => .unit
  | .unitTT => .unitTT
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
  | .coe A P a b p u =>
      .coe (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ b) (subst σ p) (subst σ u)
  | .hcom A a b c p q =>
      .hcom (subst σ A) (subst σ a) (subst σ b) (subst σ c) (subst σ p) (subst σ q)
  | .hsetWitness A => .hsetWitness (subst σ A)
  | .trunc A => .trunc (subst σ A)
  | .truncIn A a => .truncIn (subst σ A) (subst σ a)
  | .truncIsProp A => .truncIsProp (subst σ A)
  | .truncElim A B w f t => .truncElim (subst σ A) (subst σ B) (subst σ w) (subst σ f) (subst σ t)
  | .quot A R => .quot (subst σ A) (subst σ R)
  | .qMk A R a => .qMk (subst σ A) (subst σ R) (subst σ a)
  | .qLift A R B f resp q =>
      .qLift (subst σ A) (subst σ R) (subst σ B) (subst σ f) (subst σ resp) (subst σ q)
  | .qSound A R a b h => .qSound (subst σ A) (subst σ R) (subst σ a) (subst σ b) (subst σ h)
  | .lem u A w => .lem u (subst σ A) (subst σ w)
  | .ac A B h => .ac (subst σ A) (subst (liftSub σ) B) (subst σ h)

def sub0 (a : HTerm) : Nat → HTerm
  | 0     => a
  | n + 1 => .var n

def subst0 (a t : HTerm) : HTerm := subst (sub0 a) t

def arrow (A B : HTerm) : HTerm := .pi A (shift B)

/-- Derived strict proposition `El p := record { holds : Path Ω p false → ⊥ }`. -/
def El (p : HTerm) : HTerm := .rec1 (.pi (.path .omega p .ofalse) .empty)

def decTy (u : Nat) (A : HTerm) : HTerm :=
  .sigma .bool (.boolRec (.type u) (shift A) (arrow (shift A) .empty) (.var 0))

def isProp (B : HTerm) : HTerm :=
  .pi B (.pi (shift B) (.path (shift (shift B)) (.var 1) (.var 0)))

def isSet (A : HTerm) : HTerm :=
  .pi A (.pi (shift A)
    (.pi (.path (shift (shift A)) (.var 1) (.var 0))
      (.pi (.path (shift (shift (shift A))) (.var 2) (.var 1))
        (.path (.path (shift (shift (shift (shift A)))) (.var 3) (.var 2))
          (.var 1) (.var 0)))))

def relTy (A : HTerm) : HTerm := arrow A (arrow A .omega)

def quotRespTy (A R B f : HTerm) : HTerm :=
  .pi A (.pi (shift A)
    (.pi (El (.app (.app (shift (shift R)) (.var 1)) (.var 0)))
      (.path (shift (shift (shift B)))
        (.app (shift (shift (shift f))) (.var 2))
        (.app (shift (shift (shift f))) (.var 1)))))

def natStepSub : Nat → HTerm
  | 0     => .nsucc (.var 1)
  | n + 1 => .var (n + 2)

def natStepTarget (C : HTerm) : HTerm := subst natStepSub C

def lookup : HCtx → Nat → Option HTerm
  | [], _      => none
  | A :: _, 0  => some (shift A)
  | _ :: Δ, n + 1 => (lookup Δ n).map shift

theorem lookup_lt_length : ∀ {Δ : HCtx} {x : Nat} {A : HTerm},
    lookup Δ x = some A → x < Δ.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: Δ, n + 1, _, h => by
      dsimp only [lookup] at h
      cases hn : lookup Δ n with
      | none => rw [hn] at h; cases h
      | some _ => exact Nat.succ_lt_succ (lookup_lt_length hn)

/-- Syntactic hSet predicate for `CcttHSet`: holds for the genuine 0-truncated type formers
    (`omega`, `empty`, `unit`, `bool`, `nat`, `El`, `pi`, `sigma`, `rec1`, `path`, `trunc`,
    `quot`) — explicitly **excluding** universes `.type u` and arbitrary type variables! -/
inductive IsHSetH : HTerm → Prop where
  | omega : IsHSetH .omega
  | empty : IsHSetH .empty
  | unit  : IsHSetH .unit
  | bool  : IsHSetH .bool
  | nat   : IsHSetH .nat
  | pi {A B} : IsHSetH B → IsHSetH (.pi A B)
  | sigma {A B} : IsHSetH A → IsHSetH B → IsHSetH (.sigma A B)
  | rec1 {A} : IsHSetH A → IsHSetH (.rec1 A)
  | path {A a b} : IsHSetH A → IsHSetH (.path A a b)
  | trunc {A} : IsHSetH (.trunc A)
  | quot {A R} : IsHSetH (.quot A R)

theorem IsHSetH.el (p : HTerm) : IsHSetH (El p) :=
  .rec1 (.pi .empty)

mutual
  inductive HasTypeH : HCtx → HTerm → HTerm → Prop where
    | var {Δ x A} :
        lookup Δ x = some A →
        HasTypeH Δ (.var x) A
    | type {Δ u} :
        HasTypeH Δ (.type u) (.type (u + 1))
    | omega {Δ} :
        HasTypeH Δ .omega (.type 0)
    | otrue {Δ} :
        HasTypeH Δ .otrue .omega
    | ofalse {Δ} :
        HasTypeH Δ .ofalse .omega
    | empty {Δ} :
        HasTypeH Δ .empty (.type 0)
    | emptyRec {Δ C e u} :
        HasTypeH Δ C (.type u) →
        HasTypeH Δ e .empty →
        HasTypeH Δ (.emptyRec C e) C
    | unit {Δ} :
        HasTypeH Δ .unit (.type 0)
    | unitTT {Δ} :
        HasTypeH Δ .unitTT .unit
    | bool {Δ} :
        HasTypeH Δ .bool (.type 0)
    | btrue {Δ} :
        HasTypeH Δ .btrue .bool
    | bfalse {Δ} :
        HasTypeH Δ .bfalse .bool
    | boolRec {Δ C t f b v} :
        HasTypeH (.bool :: Δ) C (.type v) →
        HasTypeH Δ t (subst0 .btrue C) →
        HasTypeH Δ f (subst0 .bfalse C) →
        HasTypeH Δ b .bool →
        HasTypeH Δ (.boolRec C t f b) (subst0 b C)
    | nat {Δ} :
        HasTypeH Δ .nat (.type 0)
    | nzero {Δ} :
        HasTypeH Δ .nzero .nat
    | nsucc {Δ n} :
        HasTypeH Δ n .nat →
        HasTypeH Δ (.nsucc n) .nat
    | natRec {Δ C z s n v} :
        HasTypeH (.nat :: Δ) C (.type v) →
        HasTypeH Δ z (subst0 .nzero C) →
        HasTypeH Δ s (.pi .nat (.pi C (natStepTarget C))) →
        HasTypeH Δ n .nat →
        HasTypeH Δ (.natRec C z s n) (subst0 n C)
    | pi {Δ A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ (.pi A B) (.type (max u v))
    | lam {Δ A b B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH (A :: Δ) b B →
        HasTypeH Δ (.lam A b) (.pi A B)
    | app {Δ f a A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ f (.pi A B) →
        HasTypeH Δ a A →
        HasTypeH Δ (.app f a) (subst0 a B)
    | sigma {Δ A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ (.sigma A B) (.type (max u v))
    | pair {Δ A B a b u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ a A →
        HasTypeH Δ b (subst0 a B) →
        HasTypeH Δ (.pair a b) (.sigma A B)
    | fst {Δ p A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ p (.sigma A B) →
        HasTypeH Δ (.fst p) A
    | snd {Δ p A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ p (.sigma A B) →
        HasTypeH Δ (.snd p) (subst0 (.fst p) B)
    | rec1 {Δ A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ (.rec1 A) (.type u)
    | mkRec1 {Δ a A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        HasTypeH Δ (.mkRec1 a) (.rec1 A)
    | proj1 {Δ r A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ r (.rec1 A) →
        HasTypeH Δ (.proj1 r) A
    | path {Δ A a b u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        HasTypeH Δ b A →
        HasTypeH Δ (.path A a b) (.type 0)
    | refl {Δ A a u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        HasTypeH Δ (.refl A a) (.path A a a)
    | coe {Δ A P a b p uTerm u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) P (.type v) →
        HasTypeH Δ a A →
        HasTypeH Δ b A →
        HasTypeH Δ p (.path A a b) →
        HasTypeH Δ uTerm (subst0 a P) →
        HasTypeH Δ (.coe A P a b p uTerm) (subst0 b P)
    | hcom {Δ A a b c p q u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        HasTypeH Δ b A →
        HasTypeH Δ c A →
        HasTypeH Δ p (.path A a b) →
        HasTypeH Δ q (.path A a c) →
        HasTypeH Δ (.hcom A a b c p q) (.path A b c)
    | hsetWitness {Δ A u} :
        IsHSetH A →
        HasTypeH Δ A (.type u) →
        HasTypeH Δ (.hsetWitness A) (isSet A)
    | trunc {Δ A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ (.trunc A) (.type 0)
    | truncIn {Δ A a u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        HasTypeH Δ (.truncIn A a) (.trunc A)
    | truncIsProp {Δ A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ (.truncIsProp A) (isProp (.trunc A))
    | truncElim {Δ A B w f t u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ B (.type v) →
        HasTypeH Δ w (isProp B) →
        HasTypeH Δ f (arrow A B) →
        HasTypeH Δ t (.trunc A) →
        HasTypeH Δ (.truncElim A B w f t) B
    | quot {Δ A R u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ R (relTy A) →
        HasTypeH Δ (.quot A R) (.type u)
    | qMk {Δ A R a u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ R (relTy A) →
        HasTypeH Δ a A →
        HasTypeH Δ (.qMk A R a) (.quot A R)
    | qLift {Δ A R B f resp q u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ R (relTy A) →
        HasTypeH Δ B (.type v) →
        HasTypeH Δ f (arrow A B) →
        HasTypeH Δ resp (quotRespTy A R B f) →
        HasTypeH Δ q (.quot A R) →
        HasTypeH Δ (.qLift A R B f resp q) B
    | qSound {Δ A R a b h u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ R (relTy A) →
        HasTypeH Δ a A →
        HasTypeH Δ b A →
        HasTypeH Δ h (El (.app (.app R a) b)) →
        HasTypeH Δ (.qSound A R a b h) (.path (.quot A R) (.qMk A R a) (.qMk A R b))
    | lem {Δ A w u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ w (isProp A) →
        HasTypeH Δ (.lem u A w) (decTy u A)
    | ac {Δ A B wA wB h u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ wA (isSet A) →
        HasTypeH (A :: Δ) wB (isSet B) →
        HasTypeH Δ h (.pi A (.trunc B)) →
        HasTypeH Δ (.ac A B h) (.trunc (.pi A B))
    | conv {Δ t A B u} :
        HasTypeH Δ t A →
        ConvH Δ A B (.type u) →
        HasTypeH Δ t B

  inductive ConvH : HCtx → HTerm → HTerm → HTerm → Prop where
    | refl {Δ t A} :
        HasTypeH Δ t A →
        ConvH Δ t t A
    | symm {Δ t u A} :
        ConvH Δ t u A →
        ConvH Δ u t A
    | trans {Δ t u v A} :
        ConvH Δ t u A →
        ConvH Δ u v A →
        ConvH Δ t v A
    | conv_ty {Δ t u A B k} :
        ConvH Δ t u A →
        ConvH Δ A B (.type k) →
        ConvH Δ t u B
    | beta_pi {Δ A b B a u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH (A :: Δ) b B →
        HasTypeH Δ a A →
        ConvH Δ (.app (.lam A b) a) (subst0 a b) (subst0 a B)
    | beta_fst {Δ A B a b u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ a A →
        HasTypeH Δ b (subst0 a B) →
        ConvH Δ (.fst (.pair a b)) a A
    | beta_snd {Δ A B a b u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ a A →
        HasTypeH Δ b (subst0 a B) →
        ConvH Δ (.snd (.pair a b)) b (subst0 a B)
    | beta_proj1 {Δ a A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        ConvH Δ (.proj1 (.mkRec1 a)) a A
    | beta_bool_true {Δ C t f v} :
        HasTypeH (.bool :: Δ) C (.type v) →
        HasTypeH Δ t (subst0 .btrue C) →
        HasTypeH Δ f (subst0 .bfalse C) →
        ConvH Δ (.boolRec C t f .btrue) t (subst0 .btrue C)
    | beta_bool_false {Δ C t f v} :
        HasTypeH (.bool :: Δ) C (.type v) →
        HasTypeH Δ t (subst0 .btrue C) →
        HasTypeH Δ f (subst0 .bfalse C) →
        ConvH Δ (.boolRec C t f .bfalse) f (subst0 .bfalse C)
    | beta_nat_zero {Δ C z s v} :
        HasTypeH (.nat :: Δ) C (.type v) →
        HasTypeH Δ z (subst0 .nzero C) →
        HasTypeH Δ s (.pi .nat (.pi C (natStepTarget C))) →
        ConvH Δ (.natRec C z s .nzero) z (subst0 .nzero C)
    | beta_nat_succ {Δ C z s n v} :
        HasTypeH (.nat :: Δ) C (.type v) →
        HasTypeH Δ z (subst0 .nzero C) →
        HasTypeH Δ s (.pi .nat (.pi C (natStepTarget C))) →
        HasTypeH Δ n .nat →
        ConvH Δ (.natRec C z s (.nsucc n)) (.app (.app s n) (.natRec C z s n)) (subst0 (.nsucc n) C)
    | pi_eta {Δ f A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ f (.pi A B) →
        ConvH Δ f (.lam A (.app (shift f) (.var 0))) (.pi A B)
    | sigma_eta {Δ p A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        HasTypeH Δ p (.sigma A B) →
        ConvH Δ p (.pair (.fst p) (.snd p)) (.sigma A B)
    | rec1_eta {Δ r A u} :
        HasTypeH Δ A (.type u) →
        HasTypeH Δ r (.rec1 A) →
        ConvH Δ r (.mkRec1 (.proj1 r)) (.rec1 A)
    | empty_eta {Δ u v} :
        HasTypeH Δ u .empty →
        HasTypeH Δ v .empty →
        ConvH Δ u v .empty
    | path_irrel {Δ A a b p q u} :
        IsHSetH A →
        HasTypeH Δ A (.type u) →
        HasTypeH Δ a A →
        HasTypeH Δ b A →
        HasTypeH Δ p (.path A a b) →
        HasTypeH Δ q (.path A a b) →
        ConvH Δ p q (.path A a b)
    | trunc_irrel {Δ A u v k} :
        HasTypeH Δ A (.type k) →
        HasTypeH Δ u (.trunc A) →
        HasTypeH Δ v (.trunc A) →
        ConvH Δ u v (.trunc A)
    | cong_pi {Δ A A' B B' u v} :
        ConvH Δ A A' (.type u) →
        ConvH (A :: Δ) B B' (.type v) →
        ConvH Δ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_sigma {Δ A A' B B' u v} :
        ConvH Δ A A' (.type u) →
        ConvH (A :: Δ) B B' (.type v) →
        ConvH Δ (.sigma A B) (.sigma A' B') (.type (max u v))
    | cong_rec1 {Δ A A' u} :
        ConvH Δ A A' (.type u) →
        ConvH Δ (.rec1 A) (.rec1 A') (.type u)
    | cong_app {Δ f f' a a' A B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        ConvH Δ f f' (.pi A B) →
        ConvH Δ a a' A →
        ConvH Δ (.app f a) (.app f' a') (subst0 a B)
    | cong_lam {Δ A b b' B u v} :
        HasTypeH Δ A (.type u) →
        HasTypeH (A :: Δ) B (.type v) →
        ConvH (A :: Δ) b b' B →
        ConvH Δ (.lam A b) (.lam A b') (.pi A B)
    | cong_mkRec1 {Δ a a' A u} :
        HasTypeH Δ A (.type u) →
        ConvH Δ a a' A →
        ConvH Δ (.mkRec1 a) (.mkRec1 a') (.rec1 A)
end

/-- `El p` is judgmentally proof-irrelevant inside `CcttHSet`, **derived** solely from
    `rec1_eta + pi_eta + empty_eta` (just as in `CcttL` and `CcttS`). -/
theorem el_proof_irrel {Δ : HCtx} {p u v : HTerm}
    (hp : HasTypeH Δ p .omega)
    (hu : HasTypeH Δ u (El p)) (hv : HasTypeH Δ v (El p))
    (hshift_u : HasTypeH (.path .omega p .ofalse :: Δ) (shift (.proj1 u))
      (.pi (.path .omega (shift p) .ofalse) .empty))
    (hshift_v : HasTypeH (.path .omega p .ofalse :: Δ) (shift (.proj1 v))
      (.pi (.path .omega (shift p) .ofalse) .empty))
    (hp_shift : HasTypeH (.path .omega p .ofalse :: Δ) (shift p) .omega) :
    ConvH Δ u v (El p) := by
  have hDom : HasTypeH Δ (.path .omega p .ofalse) (.type 0) := .path .omega hp .ofalse
  have hPi : HasTypeH Δ (.pi (.path .omega p .ofalse) .empty) (.type 0) := .pi hDom .empty
  have hpu : HasTypeH Δ (.proj1 u) (.pi (.path .omega p .ofalse) .empty) := .proj1 hPi hu
  have hpv : HasTypeH Δ (.proj1 v) (.pi (.path .omega p .ofalse) .empty) := .proj1 hPi hv
  have hAppU : HasTypeH (.path .omega p .ofalse :: Δ) (.app (shift (.proj1 u)) (.var 0)) .empty :=
    .app (.path .omega hp_shift .ofalse) .empty hshift_u (.var rfl)
  have hAppV : HasTypeH (.path .omega p .ofalse :: Δ) (.app (shift (.proj1 v)) (.var 0)) .empty :=
    .app (.path .omega hp_shift .ofalse) .empty hshift_v (.var rfl)
  have hLamEq : ConvH Δ
      (.lam (.path .omega p .ofalse) (.app (shift (.proj1 u)) (.var 0)))
      (.lam (.path .omega p .ofalse) (.app (shift (.proj1 v)) (.var 0)))
      (.pi (.path .omega p .ofalse) .empty) :=
    .cong_lam hDom .empty (.empty_eta hAppU hAppV)
  have hProjEq : ConvH Δ (.proj1 u) (.proj1 v) (.pi (.path .omega p .ofalse) .empty) :=
    .trans (.pi_eta hDom .empty hpu) (.trans hLamEq (.symm (.pi_eta hDom .empty hpv)))
  exact .trans (.rec1_eta hPi hu) (.trans (.cong_mkRec1 hPi hProjEq) (.symm (.rec1_eta hPi hv)))

end CcttHSet

/-! ## Part 3: Reverse Translation `bwdHSet : CcttHSet → CicS + em` (Theorem 6a) -/

open CcttHSet in
/-- Reverse translation `bwdHSet d e` from `CcttHSet` (at context depth `d`) into `CicS`
    (with `emAx` placed at de Bruijn index `d`). -/
def bwdHSet (d : Nat) : HTerm → CicS.Term
  | .var x => if x < d then .var x else .var (x + 1)
  | .type u => .type u
  | .omega => .prop
  | .otrue => .pTrue
  | .ofalse => .pFalse
  | .empty => .empty
  | .emptyRec C e => .emptyRec (bwdHSet d C) (bwdHSet d e)
  | .unit => .unit
  | .unitTT => .unitTT
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec C t f b => .boolRec (bwdHSet (d + 1) C) (bwdHSet d t) (bwdHSet d f) (bwdHSet d b)
  | .nat => .nat
  | .nzero => .nzero
  | .nsucc n => .nsucc (bwdHSet d n)
  | .natRec C z s n => .natRec (bwdHSet (d + 1) C) (bwdHSet d z) (bwdHSet d s) (bwdHSet d n)
  | .pi A B => .pi (bwdHSet d A) (bwdHSet (d + 1) B)
  | .lam A b => .lam (bwdHSet d A) (bwdHSet (d + 1) b)
  | .app f a => .app (bwdHSet d f) (bwdHSet d a)
  | .sigma A B => .sigma (bwdHSet d A) (bwdHSet (d + 1) B)
  | .pair a b => .pair (bwdHSet d a) (bwdHSet d b)
  | .fst p => .fst (bwdHSet d p)
  | .snd p => .snd (bwdHSet d p)
  | .rec1 A => .rec1 (bwdHSet d A)
  | .mkRec1 a => .mkRec1 (bwdHSet d a)
  | .proj1 r => .proj1 (bwdHSet d r)
  | .path A a b => .prf (.eq (bwdHSet d A) (bwdHSet d a) (bwdHSet d b))
  | .refl A a => .refl (bwdHSet d A) (bwdHSet d a)
  | .coe A P a b p u =>
      .eqRec (bwdHSet d A) (bwdHSet (d + 1) P) (bwdHSet d a) (bwdHSet d b) (bwdHSet d p) (bwdHSet d u)
  | .hcom A a b c p q =>
      hcomTerm (bwdHSet d A) (bwdHSet d a) (bwdHSet d b) (bwdHSet d c) (bwdHSet d p) (bwdHSet d q)
  | .hsetWitness A => hsetWitTerm (bwdHSet d A)
  | .trunc A => .prf (.nonempty (bwdHSet d A))
  | .truncIn A a => .nonemptyIntro (bwdHSet d A) (bwdHSet d a)
  | .truncIsProp A => truncIsPropTerm (bwdHSet d A)
  | .truncElim A _ _ f t => .app (bwdHSet d f) (.choice (bwdHSet d A) (bwdHSet d t))
  | .quot A R => .quot (bwdHSet d A) (bwdHSet d R)
  | .qMk A R a => .quotMk (bwdHSet d A) (bwdHSet d R) (bwdHSet d a)
  | .qLift A R B f resp q =>
      .quotLift (bwdHSet d A) (bwdHSet d R) (bwdHSet d B) (bwdHSet d f)
        (wrapResp (bwdHSet d A) (bwdHSet d R) (bwdHSet d resp)) (bwdHSet d q)
  | .qSound A R a b h =>
      .quotSound (bwdHSet d A) (bwdHSet d R) (bwdHSet d a) (bwdHSet d b)
        (elToPrf (.var d) (.app (.app (bwdHSet d R) (bwdHSet d a)) (bwdHSet d b)) (bwdHSet d h))
  | .lem u A _ => mkLemTerm (.var d) u (bwdHSet d A)
  | .ac A B h => acTerm (bwdHSet d A) (bwdHSet (d + 1) B) (bwdHSet d h)

def bwdHSetCtx : CcttHSet.HCtx → CicS.Ctx
  | []     => []
  | A :: Δ => bwdHSet Δ.length A :: bwdHSetCtx Δ

theorem bwdHSetCtx_length : ∀ Δ : CcttHSet.HCtx, (bwdHSetCtx Δ).length = Δ.length
  | []     => rfl
  | _ :: Δ => congrArg (· + 1) (bwdHSetCtx_length Δ)

/-! ### Renaming & Substitution Commutation for `bwdHSet` -/

private def liftN (k : Nat) (x : Nat) : Nat :=
  if x < k then x else x + 1

private theorem liftRen_liftN_H (k : Nat) : ∀ x, CcttHSet.liftRen (liftN k) x = liftN (k + 1) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [CcttHSet.liftRen, liftN]
      cases Nat.decLt n k with
      | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
      | isFalse h =>
        have h' : ¬ n + 1 < k + 1 := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        rw [if_neg h, if_neg h']

private theorem liftRen_liftN_S (k : Nat) : ∀ x, CicS.liftRen (liftN k) x = liftN (k + 1) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [CicS.liftRen, liftN]
      cases Nat.decLt n k with
      | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
      | isFalse h =>
        have h' : ¬ n + 1 < k + 1 := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        rw [if_neg h, if_neg h']

private theorem hRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t, CcttHSet.ren ρ₁ t = CcttHSet.ren ρ₂ t := by
  have hl : ∀ {f g : Nat → Nat}, (∀ x, f x = g x) → ∀ x, CcttHSet.liftRen f x = CcttHSet.liftRen g x := by
    intro f g hfg x; cases x with | zero => rfl | succ n => exact congrArg (· + 1) (hfg n)
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var x => exact congrArg CcttHSet.HTerm.var (h x)
  | type _ | omega | otrue | ofalse | empty | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | emptyRec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | truncIn _ _ ih1 ih2 | quot _ _ ih1 ih2 | lem _ _ _ ih1 ih2 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 h]
  | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih
  | hsetWitness _ ih | trunc _ ih | truncIsProp _ ih =>
      dsimp only [CcttHSet.ren]; rw [ih h]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 (hl h)]
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 | natRec _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CcttHSet.ren]; rw [ih1 (hl h), ih2 h, ih3 h, ih4 h]
  | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 h, ih3 h]
  | coe _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 (hl h), ih3 h, ih4 h, ih5 h, ih6 h]
  | hcom _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 | qLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h, ih6 h]
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 | qSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h]
  | ac _ _ _ ih1 ih2 ih3 =>
      dsimp only [CcttHSet.ren]; rw [ih1 h, ih2 (hl h), ih3 h]

theorem bwdHSet_liftShift : ∀ (t : CcttHSet.HTerm) (d k : Nat),
    bwdHSet (d + k + 1) (CcttHSet.ren (liftN k) t) =
    CicS.ren (liftN k) (bwdHSet (d + k) t) := by
  intro t
  induction t with
  | var x =>
    intro d k
    dsimp only [CcttHSet.ren, bwdHSet, liftN]
    cases Nat.decLt x k with
    | isTrue hxk =>
      have hxd : x < d + k := Nat.lt_of_lt_of_le hxk (Nat.le_add_left k d)
      rw [if_pos hxk, if_pos (Nat.lt_succ_of_lt hxd), if_pos hxd]
      dsimp only [CicS.ren, liftN]; rw [if_pos hxk]
    | isFalse hxk =>
      rw [if_neg hxk]
      cases Nat.decLt x (d + k) with
      | isTrue hxd =>
        rw [if_pos (Nat.succ_lt_succ hxd), if_pos hxd]
        dsimp only [CicS.ren, liftN]; rw [if_neg hxk]
      | isFalse hxd =>
        have hxd1 : ¬ x + 1 < d + k + 1 := fun hc => hxd (Nat.lt_of_succ_lt_succ hc)
        have hx1k : ¬ x + 1 < k := fun hc => hxk (Nat.lt_of_le_of_lt (Nat.le_succ x) hc)
        rw [if_neg hxd1, if_neg hxd]
        dsimp only [CicS.ren, liftN]; rw [if_neg hx1k]
  | type _ | omega | otrue | ofalse | empty | unit | unitTT | bool | btrue | bfalse | nat | nzero =>
    intro _ _; rfl
  | emptyRec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | truncIn _ _ ih1 ih2 | quot _ _ ih1 ih2 =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]; rw [ih1 d k, ih2 d k]
  | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih | trunc _ ih =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]; rw [ih d k]
  | hsetWitness _ ih =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet]; rw [cicS_ren_hsetWitTerm, ih d k]
  | truncIsProp _ ih =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet]; rw [cicS_ren_truncIsPropTerm, ih d k]
  | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3 =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]; rw [ih1 d k, ih2 d k, ih3 d k]
  | pi A B ihA ihB | lam A B ihA ihB | sigma A B ihA ihB =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]
    rw [ihA d k, hRen_ext (liftRen_liftN_H k) B, cicS_ren_ext (liftRen_liftN_S k)]
    exact congrArg _ (ihB d (k + 1))
  | boolRec C t f b ihC iht ihf ihb | natRec C t f b ihC iht ihf ihb =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]
    rw [hRen_ext (liftRen_liftN_H k) C, cicS_ren_ext (liftRen_liftN_S k)]
    have hC := ihC d (k + 1); rw [← Nat.add_assoc] at hC
    rw [hC, iht d k, ihf d k, ihb d k]
  | coe A P a b p u ihA ihP iha ihb ihp ihu =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]
    rw [ihA d k, hRen_ext (liftRen_liftN_H k) P, cicS_ren_ext (liftRen_liftN_S k)]
    have hP := ihP d (k + 1); rw [← Nat.add_assoc] at hP
    rw [hP, iha d k, ihb d k, ihp d k, ihu d k]
  | hcom A a b c p q ihA iha ihb ihc ihp ihq =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet]
    rw [cicS_ren_hcomTerm, ihA d k, iha d k, ihb d k, ihc d k, ihp d k, ihq d k]
  | truncElim A _ _ f t ihA _ _ ihf iht =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]; rw [ihA d k, ihf d k, iht d k]
  | qLift A R B f resp q ihA ihR ihB ihf ihr ihq =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]
    rw [cicS_ren_wrapResp, ihA d k, ihR d k, ihB d k, ihf d k, ihr d k, ihq d k]
  | qSound A R a b h ihA ihR iha ihb ihh =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet, CicS.ren]
    rw [cicS_ren_elToPrf]; dsimp only [CicS.ren, liftN]
    have hnk : ¬ d + k < k := Nat.not_lt_of_le (Nat.le_add_left k d)
    rw [if_neg hnk, ihA d k, ihR d k, iha d k, ihb d k, ihh d k]
  | lem u A _ ihA _ =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet]
    rw [cicS_ren_mkLemTerm]; dsimp only [CicS.ren, liftN]
    have hnk : ¬ d + k < k := Nat.not_lt_of_le (Nat.le_add_left k d)
    rw [if_neg hnk, ihA d k]
  | ac A B h ihA ihB ihh =>
    intro d k; dsimp only [CcttHSet.ren, bwdHSet]
    rw [cicS_ren_acTerm, ihA d k, hRen_ext (liftRen_liftN_H k) B,
        cicS_ren_ext (liftRen_liftN_S k)]
    have hB := ihB d (k + 1); rw [← Nat.add_assoc] at hB
    rw [hB, ihh d k]

theorem bwdHSet_shift (d : Nat) (t : CcttHSet.HTerm) :
    bwdHSet (d + 1) (CcttHSet.shift t) = CicS.shift (bwdHSet d t) := by
  dsimp only [CcttHSet.shift, CicS.shift]
  have h0 : ∀ x, x + 1 = liftN 0 x := fun _ => rfl
  rw [hRen_ext h0 t, cicS_ren_ext h0]
  exact bwdHSet_liftShift t d 0

private def hSubAt (k : Nat) (a : CcttHSet.HTerm) (x : Nat) : CcttHSet.HTerm :=
  if x < k then .var x else if x = k then a else .var (x - 1)

private def sSubAt (k : Nat) (a : CicS.Term) (x : Nat) : CicS.Term :=
  if x < k then .var x else if x = k then a else .var (x - 1)

private theorem hSub_ext {σ₁ σ₂ : Nat → CcttHSet.HTerm} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t, CcttHSet.subst σ₁ t = CcttHSet.subst σ₂ t := by
  have hl : ∀ {f g : Nat → CcttHSet.HTerm}, (∀ x, f x = g x) → ∀ x, CcttHSet.liftSub f x = CcttHSet.liftSub g x := by
    intro f g hfg x; cases x with | zero => rfl | succ n => exact congrArg CcttHSet.shift (hfg n)
  intro t
  induction t generalizing σ₁ σ₂ with
  | var x => exact h x
  | type _ | omega | otrue | ofalse | empty | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | emptyRec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | truncIn _ _ ih1 ih2 | quot _ _ ih1 ih2 | lem _ _ _ ih1 ih2 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 h]
  | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih
  | hsetWitness _ ih | trunc _ ih | truncIsProp _ ih =>
      dsimp only [CcttHSet.subst]; rw [ih h]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sigma _ _ ih1 ih2 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 (hl h)]
  | boolRec _ _ _ _ ih1 ih2 ih3 ih4 | natRec _ _ _ _ ih1 ih2 ih3 ih4 =>
      dsimp only [CcttHSet.subst]; rw [ih1 (hl h), ih2 h, ih3 h, ih4 h]
  | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 h, ih3 h]
  | coe _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 (hl h), ih3 h, ih4 h, ih5 h, ih6 h]
  | hcom _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 | qLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h, ih6 h]
  | truncElim _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 | qSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h]
  | ac _ _ _ ih1 ih2 ih3 =>
      dsimp only [CcttHSet.subst]; rw [ih1 h, ih2 (hl h), ih3 h]

private theorem liftSub_hSubAt (k : Nat) (a : CcttHSet.HTerm) :
    ∀ x, CcttHSet.liftSub (hSubAt k a) x = hSubAt (k + 1) (CcttHSet.shift a) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [CcttHSet.liftSub, hSubAt]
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
          cases n with
          | zero =>
            cases k with
            | zero => exact False.elim (heq rfl)
            | succ _ => exact False.elim (hlt (Nat.zero_lt_succ _))
          | succ m => rfl

private theorem liftSub_sSubAt (k : Nat) (a : CicS.Term) :
    ∀ x, CicS.liftSub (sSubAt k a) x = sSubAt (k + 1) (CicS.shift a) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [CicS.liftSub, sSubAt]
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
          cases n with
          | zero =>
            cases k with
            | zero => exact False.elim (heq rfl)
            | succ _ => exact False.elim (hlt (Nat.zero_lt_succ _))
          | succ m => rfl

theorem bwdHSet_subAt : ∀ (t : CcttHSet.HTerm) (d k : Nat) (a : CcttHSet.HTerm),
    bwdHSet (d + k) (CcttHSet.subst (hSubAt k a) t) =
    CicS.subst (sSubAt k (bwdHSet (d + k) a)) (bwdHSet (d + k + 1) t) := by
  intro t
  induction t with
  | var x =>
    intro d k a
    dsimp only [CcttHSet.subst, hSubAt]
    cases Nat.decLt x k with
    | isTrue hlt =>
      have hxd : x < d + k := Nat.lt_of_lt_of_le hlt (Nat.le_add_left k d)
      rw [if_pos hlt]; dsimp only [bwdHSet]
      rw [if_pos hxd, if_pos (Nat.lt_succ_of_lt hxd)]
      dsimp only [CicS.subst, sSubAt]; rw [if_pos hlt]
    | isFalse hlt =>
      rw [if_neg hlt]
      cases Nat.decEq x k with
      | isTrue heq =>
        subst heq
        have hkd1 : x < d + x + 1 := Nat.lt_succ_of_le (Nat.le_add_left x d)
        rw [if_pos rfl]; dsimp only [bwdHSet]; rw [if_pos hkd1]
        dsimp only [CicS.subst, sSubAt]; rw [if_neg hlt, if_pos rfl]
      | isFalse heq =>
        rw [if_neg heq]
        have hgt : k < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        cases x with
        | zero => exact False.elim (Nat.not_lt_zero k hgt)
        | succ m =>
          have hmk : k ≤ m := Nat.le_of_lt_succ hgt
          rw [Nat.add_sub_cancel]; dsimp only [bwdHSet]
          cases Nat.decLt m (d + k) with
          | isTrue hmd =>
            rw [if_pos hmd, if_pos (Nat.succ_lt_succ hmd)]
            dsimp only [CicS.subst, sSubAt]; rw [if_neg hlt, if_neg heq]; rfl
          | isFalse hmd =>
            have hmd1 : ¬ m + 1 < d + k + 1 := fun hc => hmd (Nat.lt_of_succ_lt_succ hc)
            have hm1k : ¬ m + 2 < k := by omega
            have hm1eq : ¬ m + 2 = k := by omega
            rw [if_neg hmd, if_neg hmd1]
            dsimp only [CicS.subst, sSubAt]; rw [if_neg hm1k, if_neg hm1eq]; rfl
  | type _ | omega | otrue | ofalse | empty | unit | unitTT | bool | btrue | bfalse | nat | nzero =>
    intro _ _ _; rfl
  | emptyRec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | truncIn _ _ ih1 ih2 | quot _ _ ih1 ih2 =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ih1 d k a, ih2 d k a]
  | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih | trunc _ ih =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ih d k a]
  | hsetWitness _ ih =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet]; rw [cicS_subst_hsetWitTerm, ih d k a]
  | truncIsProp _ ih =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet]; rw [cicS_subst_truncIsPropTerm, ih d k a]
  | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3 =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ih1 d k a, ih2 d k a, ih3 d k a]
  | pi A B ihA ihB | lam A B ihA ihB | sigma A B ihA ihB =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [ihA d k a, hSub_ext (liftSub_hSubAt k a) B,
        cicS_subst_ext (liftSub_sSubAt k (bwdHSet (d + k) a)), ← bwdHSet_shift (d + k) a]
    exact congrArg _ (ihB d (k + 1) (CcttHSet.shift a))
  | boolRec C t f b ihC iht ihf ihb | natRec C t f b ihC iht ihf ihb =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [hSub_ext (liftSub_hSubAt k a) C,
        cicS_subst_ext (liftSub_sSubAt k (bwdHSet (d + k) a)), ← bwdHSet_shift (d + k) a]
    have hC := ihC d (k + 1) (CcttHSet.shift a); rw [← Nat.add_assoc] at hC
    rw [hC, iht d k a, ihf d k a, ihb d k a]
  | coe A P x y p u ihA ihP ihx ihy ihp ihu =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [ihA d k a, hSub_ext (liftSub_hSubAt k a) P,
        cicS_subst_ext (liftSub_sSubAt k (bwdHSet (d + k) a)), ← bwdHSet_shift (d + k) a]
    have hP := ihP d (k + 1) (CcttHSet.shift a); rw [← Nat.add_assoc] at hP
    rw [hP, ihx d k a, ihy d k a, ihp d k a, ihu d k a]
  | hcom A x y z p q ihA ihx ihy ihz ihp ihq =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet]
    rw [cicS_subst_hcomTerm, ihA d k a, ihx d k a, ihy d k a, ihz d k a, ihp d k a, ihq d k a]
  | truncElim A _ _ f t ihA _ _ ihf iht =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ihA d k a, ihf d k a, iht d k a]
  | qLift A R B f resp q ihA ihR ihB ihf ihr ihq =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [cicS_subst_wrapResp, ihA d k a, ihR d k a, ihB d k a, ihf d k a, ihr d k a, ihq d k a]
  | qSound A R x y h ihA ihR ihx ihy ihh =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [cicS_subst_elToPrf]; dsimp only [CicS.subst, sSubAt]
    have hlt : ¬ d + k + 1 < k := by omega
    have heq : ¬ d + k + 1 = k := by omega
    rw [if_neg hlt, if_neg heq, ihA d k a, ihR d k a, ihx d k a, ihy d k a, ihh d k a]; rfl
  | lem u A _ ihA _ =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet]
    rw [cicS_subst_mkLemTerm]; dsimp only [CicS.subst, sSubAt]
    have hlt : ¬ d + k + 1 < k := by omega
    have heq : ¬ d + k + 1 = k := by omega
    rw [if_neg hlt, if_neg heq, ihA d k a]; rfl
  | ac A B h ihA ihB ihh =>
    intro d k a; dsimp only [CcttHSet.subst, bwdHSet]
    rw [cicS_subst_acTerm, ihA d k a, hSub_ext (liftSub_hSubAt k a) B,
        cicS_subst_ext (liftSub_sSubAt k (bwdHSet (d + k) a)), ← bwdHSet_shift (d + k) a]
    have hB := ihB d (k + 1) (CcttHSet.shift a); rw [← Nat.add_assoc] at hB
    rw [hB, ihh d k a]

theorem bwdHSet_subst0 (d : Nat) (a t : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.subst0 a t) =
    CicS.subst0 (bwdHSet d a) (bwdHSet (d + 1) t) := by
  have h1 : ∀ x, CcttHSet.sub0 a x = hSubAt 0 a x := fun | 0 => rfl | _ + 1 => rfl
  have h2 : ∀ x, CicS.sub0 (bwdHSet d a) x = sSubAt 0 (bwdHSet d a) x := fun | 0 => rfl | _ + 1 => rfl
  dsimp only [CcttHSet.subst0, CicS.subst0]
  rw [hSub_ext h1 t, cicS_subst_ext h2]
  exact bwdHSet_subAt t d 0 a

theorem bwdHSet_arrow (d : Nat) (A B : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.arrow A B) = CicS.arrow (bwdHSet d A) (bwdHSet d B) := by
  dsimp only [CcttHSet.arrow, CicS.arrow, bwdHSet]; rw [bwdHSet_shift]

theorem bwdHSet_relTy (d : Nat) (A : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.relTy A) = CicS.relTy (bwdHSet d A) := by
  dsimp only [CcttHSet.relTy, CicS.relTy]; rw [bwdHSet_arrow, bwdHSet_arrow]; rfl

theorem bwdHSet_El (d : Nat) (p : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.El p) = elCicS (bwdHSet d p) := rfl

theorem bwdHSet_decTy (d u : Nat) (A : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.decTy u A) = cicDecTy u (bwdHSet d A) := by
  dsimp only [CcttHSet.decTy, cicDecTy, bwdHSet]
  rw [bwdHSet_arrow, bwdHSet_shift, if_pos (Nat.zero_lt_succ d)]; rfl

theorem bwdHSet_isProp (d : Nat) (B : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.isProp B) = cicIsProp (bwdHSet d B) := by
  dsimp only [CcttHSet.isProp, cicIsProp, bwdHSet]
  rw [bwdHSet_shift, bwdHSet_shift, bwdHSet_shift,
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ d)), if_pos (Nat.zero_lt_succ (d + 1))]

theorem bwdHSet_isSet (d : Nat) (A : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.isSet A) = cicIsSet (bwdHSet d A) := by
  dsimp only [CcttHSet.isSet, cicIsSet, bwdHSet]
  rw [bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift,
      bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift,
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ d)),
      if_pos (Nat.zero_lt_succ (d + 1)),
      if_pos (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ d))),
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1))),
      if_pos (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ d)))),
      if_pos (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1)))),
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ (d + 2))),
      if_pos (Nat.zero_lt_succ (d + 3))]

theorem bwdHSet_quotRespTy (d : Nat) (A R B f : CcttHSet.HTerm) :
    bwdHSet d (CcttHSet.quotRespTy A R B f) =
    hQuotRespCic (bwdHSet d A) (bwdHSet d R) (bwdHSet d B) (bwdHSet d f) := by
  dsimp only [CcttHSet.quotRespTy, hQuotRespCic, bwdHSet]
  rw [bwdHSet_El]; dsimp only [bwdHSet]
  rw [bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift,
      bwdHSet_shift, bwdHSet_shift, bwdHSet_shift, bwdHSet_shift,
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ d)),
      if_pos (Nat.zero_lt_succ (d + 1)),
      if_pos (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ d))),
      if_pos (Nat.succ_lt_succ (Nat.zero_lt_succ (d + 1)))]

private theorem bwdHSet_natStepTarget_aux :
    ∀ (C : CcttHSet.HTerm) (d k : Nat),
      bwdHSet (d + k + 2) (CcttHSet.subst (fun x =>
        if x < k then .var x
        else if x = k then .nsucc (.var (k + 1))
        else .var (x + 1)) C) =
      CicS.subst (fun x =>
        if x < k then .var x
        else if x = k then .nsucc (.var (k + 1))
        else .var (x + 1)) (bwdHSet (d + k + 1) C) := by
  intro C
  induction C with
  | var x =>
    intro d k
    dsimp only [CcttHSet.subst]
    cases Nat.decLt x k with
    | isTrue hlt =>
      have h1 : x < d + k + 1 := Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_add_left k d) (Nat.le_succ _))
      rw [if_pos hlt]; dsimp only [bwdHSet]
      rw [if_pos (Nat.lt_succ_of_lt h1), if_pos h1]
      dsimp only [CicS.subst]; rw [if_pos hlt]
    | isFalse hlt =>
      rw [if_neg hlt]
      cases Nat.decEq x k with
      | isTrue heq =>
        subst heq
        have h1 : x < d + x + 1 := Nat.lt_succ_of_le (Nat.le_add_left x d)
        have h2 : x + 1 < d + x + 2 := Nat.succ_lt_succ h1
        rw [if_pos rfl]; dsimp only [bwdHSet]; rw [if_pos h2, if_pos h1]
        dsimp only [CicS.subst]; rw [if_neg hlt, if_pos rfl]
      | isFalse heq =>
        rw [if_neg heq]
        dsimp only [bwdHSet]
        cases Nat.decLt x (d + k + 1) with
        | isTrue hx1 =>
          rw [if_pos (Nat.succ_lt_succ hx1), if_pos hx1]
          dsimp only [CicS.subst]; rw [if_neg hlt, if_neg heq]
        | isFalse hx1 =>
          have hx2 : ¬ x + 1 < d + k + 2 := fun hc => hx1 (Nat.lt_of_succ_lt_succ hc)
          have hxk : ¬ x + 1 < k := fun hc => hlt (Nat.lt_of_le_of_lt (Nat.le_succ x) hc)
          have hxeq : ¬ x + 1 = k := fun hc =>
            Nat.not_lt_of_le (Nat.le_of_not_lt hlt) (hc ▸ Nat.lt_succ_self x)
          rw [if_neg hx2, if_neg hx1]
          dsimp only [CicS.subst]; rw [if_neg hxk, if_neg hxeq]
  | type _ | omega | otrue | ofalse | empty | unit | unitTT | bool | btrue | bfalse | nat | nzero =>
    intro _ _; rfl
  | emptyRec _ _ ih1 ih2 | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2
  | truncIn _ _ ih1 ih2 | quot _ _ ih1 ih2 =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ih1 d k, ih2 d k]
  | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih | trunc _ ih =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ih d k]
  | hsetWitness _ ih =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet]; rw [cicS_subst_hsetWitTerm, ih d k]
  | truncIsProp _ ih =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet]; rw [cicS_subst_truncIsPropTerm, ih d k]
  | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3 =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ih1 d k, ih2 d k, ih3 d k]
  | pi A B ihA ihB | lam A B ihA ihB | sigma A B ihA ihB =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    have hlH : ∀ x, CcttHSet.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CcttHSet.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    have hlS : ∀ x, CicS.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CicS.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    rw [ihA d k, hSub_ext hlH B, cicS_subst_ext hlS]
    exact congrArg _ (ihB d (k + 1))
  | boolRec M t f b ihM iht ihf ihb | natRec M t f b ihM iht ihf ihb =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    have hlH : ∀ x, CcttHSet.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CcttHSet.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    have hlS : ∀ x, CicS.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CicS.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    rw [hSub_ext hlH M, cicS_subst_ext hlS]
    have hM := ihM d (k + 1); rw [show d + (k + 1) + 2 = d + k + 2 + 1 by omega, show d + (k + 1) + 1 = d + k + 1 + 1 by omega] at hM
    rw [hM, iht d k, ihf d k, ihb d k]
  | coe A P a b p u ihA ihP iha ihb ihp ihu =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    have hlH : ∀ x, CcttHSet.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CcttHSet.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    have hlS : ∀ x, CicS.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CicS.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    rw [ihA d k, hSub_ext hlH P, cicS_subst_ext hlS]
    have hP := ihP d (k + 1); rw [show d + (k + 1) + 2 = d + k + 2 + 1 by omega, show d + (k + 1) + 1 = d + k + 1 + 1 by omega] at hP
    rw [hP, iha d k, ihb d k, ihp d k, ihu d k]
  | hcom A a b c p q ihA iha ihb ihc ihp ihq =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet]
    rw [cicS_subst_hcomTerm, ihA d k, iha d k, ihb d k, ihc d k, ihp d k, ihq d k]
  | truncElim A _ _ f t ihA _ _ ihf iht =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]; rw [ihA d k, ihf d k, iht d k]
  | qLift A R B f resp q ihA ihR ihB ihf ihr ihq =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [cicS_subst_wrapResp, ihA d k, ihR d k, ihB d k, ihf d k, ihr d k, ihq d k]
  | qSound A R a b h ihA ihR iha ihb ihh =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet, CicS.subst]
    rw [cicS_subst_elToPrf]; dsimp only [CicS.subst]
    have hlt : ¬ d + k + 1 < k := by omega
    have heq : ¬ d + k + 1 = k := by omega
    rw [if_neg hlt, if_neg heq, ihA d k, ihR d k, iha d k, ihb d k, ihh d k]
  | lem u A _ ihA _ =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet]
    rw [cicS_subst_mkLemTerm]; dsimp only [CicS.subst]
    have hlt : ¬ d + k + 1 < k := by omega
    have heq : ¬ d + k + 1 = k := by omega
    rw [if_neg hlt, if_neg heq, ihA d k]
  | ac A B h ihA ihB ihh =>
    intro d k; dsimp only [CcttHSet.subst, bwdHSet]
    have hlH : ∀ x, CcttHSet.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CcttHSet.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    have hlS : ∀ x, CicS.liftSub (fun y => if y < k then .var y else if y = k then .nsucc (.var (k + 1)) else .var (y + 1)) x =
        if x < k + 1 then .var x else if x = k + 1 then .nsucc (.var (k + 1 + 1)) else .var (x + 1) := by
      intro x; cases x with
      | zero => rfl
      | succ n =>
        dsimp only [CicS.liftSub]
        cases Nat.decLt n k with
        | isTrue h => rw [if_pos h, if_pos (Nat.succ_lt_succ h)]; rfl
        | isFalse h =>
          rw [if_neg h, if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc))]
          cases Nat.decEq n k with
          | isTrue he => rw [if_pos he, if_pos (congrArg (· + 1) he)]; rfl
          | isFalse he => rw [if_neg he, if_neg (fun hc => he (Nat.succ.inj hc))]; rfl
    rw [cicS_subst_acTerm, ihA d k, hSub_ext hlH B, cicS_subst_ext hlS]
    have hB := ihB d (k + 1); rw [show d + (k + 1) + 2 = d + k + 2 + 1 by omega, show d + (k + 1) + 1 = d + k + 1 + 1 by omega] at hB
    rw [hB, ihh d k]

theorem bwdHSet_natStepTarget (d : Nat) (C : CcttHSet.HTerm) :
    bwdHSet (d + 2) (CcttHSet.natStepTarget C) =
    CicS.natStepTarget (bwdHSet (d + 1) C) := by
  have h1 : ∀ x, CcttHSet.natStepSub x =
      (if x < 0 then .var x else if x = 0 then .nsucc (.var 1) else .var (x + 1)) :=
    fun | 0 => rfl | _ + 1 => rfl
  have h2 : ∀ x, CicS.natStepSub x =
      (if x < 0 then .var x else if x = 0 then .nsucc (.var 1) else .var (x + 1)) :=
    fun | 0 => rfl | _ + 1 => rfl
  dsimp only [CcttHSet.natStepTarget, CicS.natStepTarget]
  rw [hSub_ext h1 C, cicS_subst_ext h2]
  exact bwdHSet_natStepTarget_aux C d 0

theorem lookup_bwdHSetCtx : ∀ {Δ : CcttHSet.HCtx} {x : Nat} {A : CcttHSet.HTerm},
    CcttHSet.lookup Δ x = some A →
    CicS.lookup (bwdHSetCtx Δ ++ [emAx]) x = some (bwdHSet Δ.length A)
  | [], _, _, h => by cases h
  | B :: Δ, 0, A, h => by
      dsimp only [CcttHSet.lookup] at h; cases h
      dsimp only [bwdHSetCtx, List.cons_append, CicS.lookup]
      exact congrArg some (bwdHSet_shift Δ.length B).symm
  | _ :: Δ, n + 1, A, h => by
      dsimp only [CcttHSet.lookup] at h
      cases hn : CcttHSet.lookup Δ n with
      | none => rw [hn] at h; cases h
      | some A' =>
        rw [hn] at h; cases h
        dsimp only [bwdHSetCtx, List.cons_append, CicS.lookup]
        rw [lookup_bwdHSetCtx hn]
        exact congrArg some (bwdHSet_shift Δ.length A').symm

/- **Theorem 6a (`bwdHSet_sound`, `bwdHSet_conv_sound`):**
   Every typing and conversion derivation in `CcttHSet` (Stratum `L + S_hSet`) translates
   soundly into `CicS` + `Classical.em` (`HasTypeS_EM` / `DefConvS_EM`). -/
mutual
  theorem bwdHSet_sound {Δ : CcttHSet.HCtx} {e B : CcttHSet.HTerm}
      (h : CcttHSet.HasTypeH Δ e B) :
      HasTypeS_EM (bwdHSetCtx Δ) (bwdHSet Δ.length e) (bwdHSet Δ.length B) := by
    match h with
    | .var hlook =>
      have hlt := CcttHSet.lookup_lt_length hlook
      dsimp only [bwdHSet]; rw [if_pos hlt]
      exact .var (lookup_bwdHSetCtx hlook)
    | .type => exact .type
    | .omega => exact .prop
    | .otrue => exact .pTrue
    | .ofalse => exact .pFalse
    | .empty => exact .empty
    | .emptyRec hC he => exact .emptyRec (bwdHSet_sound hC) (bwdHSet_sound he)
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec hC ht hf hb =>
      have ht' := bwdHSet_sound ht; rw [bwdHSet_subst0] at ht'
      have hf' := bwdHSet_sound hf; rw [bwdHSet_subst0] at hf'
      have hr := CicS.HasTypeS.boolRec (bwdHSet_sound hC) ht' hf' (bwdHSet_sound hb)
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc (bwdHSet_sound hn)
    | .natRec hC hz hs hn =>
      have hz' := bwdHSet_sound hz; rw [bwdHSet_subst0] at hz'
      have hs' := bwdHSet_sound hs
      dsimp only [bwdHSet] at hs'; rw [bwdHSet_natStepTarget] at hs'
      have hr := CicS.HasTypeS.natRec (bwdHSet_sound hC) hz' hs' (bwdHSet_sound hn)
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .pi hA hB => exact .pi (bwdHSet_sound hA) (bwdHSet_sound hB)
    | .lam hA hB hb => exact .lam (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound hb)
    | .app hA hB hf ha =>
      have hr := CicS.HasTypeS.app (bwdHSet_sound hA) (bwdHSet_sound hB)
        (bwdHSet_sound hf) (bwdHSet_sound ha)
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .sigma hA hB => exact .sigma (bwdHSet_sound hA) (bwdHSet_sound hB)
    | .pair hA hB ha hb =>
      have hb' := bwdHSet_sound hb; rw [bwdHSet_subst0] at hb'
      exact .pair (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound ha) hb'
    | .fst hA hB hp => exact .fst (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound hp)
    | .snd hA hB hp =>
      have hr := CicS.HasTypeS.snd (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound hp)
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .rec1 hA => exact .rec1 (bwdHSet_sound hA)
    | .mkRec1 hA ha => exact .mkRec1 (bwdHSet_sound hA) (bwdHSet_sound ha)
    | .proj1 hA hr => exact .proj1 (bwdHSet_sound hA) (bwdHSet_sound hr)
    | .path hA ha hb => exact .prf (.eq (bwdHSet_sound hA) (bwdHSet_sound ha) (bwdHSet_sound hb))
    | .refl hA ha => exact .refl (bwdHSet_sound hA) (bwdHSet_sound ha)
    | .coe hA hP ha hb hp hu =>
      have hu' := bwdHSet_sound hu; rw [bwdHSet_subst0] at hu'
      have hr := CicS.HasTypeS.eqRec (bwdHSet_sound hA) (bwdHSet_sound hP)
        (bwdHSet_sound ha) (bwdHSet_sound hb) (bwdHSet_sound hp) hu'
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .hcom hA ha hb hc hp hq =>
      exact cicS_hcomTerm_typed (bwdHSet_sound hA) (bwdHSet_sound ha) (bwdHSet_sound hb)
        (bwdHSet_sound hc) (bwdHSet_sound hp) (bwdHSet_sound hq)
    | .hsetWitness _ hA =>
      rw [bwdHSet_isSet]
      exact cicS_hsetWitTerm_typed (bwdHSet_sound hA)
    | .trunc hA => exact .prf (.nonempty (bwdHSet_sound hA))
    | .truncIn hA ha => exact .nonemptyIntro (bwdHSet_sound hA) (bwdHSet_sound ha)
    | .truncIsProp hA =>
      rw [bwdHSet_isProp]
      exact cicS_truncIsPropTerm_typed (bwdHSet_sound hA)
    | .truncElim hA hB _ hf ht =>
      have hf' := bwdHSet_sound hf; rw [bwdHSet_arrow] at hf'
      have hr := CicS.HasTypeS.app (bwdHSet_sound hA) (cicS_weaken (bwdHSet_sound hB))
        hf' (.choice (bwdHSet_sound hA) (bwdHSet_sound ht))
      rw [cicS_subst0_shift] at hr; exact hr
    | .quot hA hR =>
      have hR' := bwdHSet_sound hR; rw [bwdHSet_relTy] at hR'
      exact .quot (bwdHSet_sound hA) hR'
    | .qMk hA hR ha =>
      have hR' := bwdHSet_sound hR; rw [bwdHSet_relTy] at hR'
      exact .quotMk (bwdHSet_sound hA) hR' (bwdHSet_sound ha)
    | .qLift hA hR hB hf hresp hq =>
      have hR' := bwdHSet_sound hR; rw [bwdHSet_relTy] at hR'
      have hf' := bwdHSet_sound hf; rw [bwdHSet_arrow] at hf'
      have hresp' := bwdHSet_sound hresp; rw [bwdHSet_quotRespTy] at hresp'
      exact .quotLift (bwdHSet_sound hA) hR' (bwdHSet_sound hB) hf'
        (cicS_wrapResp_typed (bwdHSet_sound hA) hR' (bwdHSet_sound hB) hf' hresp')
        (bwdHSet_sound hq)
    | .qSound (R := R) (a := a) (b := b) hA hR ha hb hh =>
      have hA' := bwdHSet_sound hA
      have hR' := bwdHSet_sound hR; rw [bwdHSet_relTy] at hR'
      have ha' := bwdHSet_sound ha
      have hb' := bwdHSet_sound hb
      have hh' := bwdHSet_sound hh; rw [bwdHSet_El] at hh'
      have hRapp : HasTypeS_EM (bwdHSetCtx Δ) (.app (.app (bwdHSet Δ.length R) (bwdHSet Δ.length a)) (bwdHSet Δ.length b)) .prop := by
        have h1 := CicS.HasTypeS.app hA' (.pi (cicS_weaken hA') .prop) hR' ha'
        dsimp only [CicS.subst0, CicS.subst] at h1; rw [cicS_sub0_shift] at h1
        exact .app hA' .prop h1 hb'
      have hem : HasTypeS_EM (bwdHSetCtx Δ) (.var Δ.length) emAx := by
        have hlook := cicS_lookup_emAx (bwdHSetCtx Δ)
        rw [bwdHSetCtx_length] at hlook; exact .var hlook
      exact .quotSound hA' hR' ha' hb' (cicS_elToPrf_typed hem hRapp hh')
    | .lem hA _ =>
      rw [bwdHSet_decTy]
      have hem : HasTypeS_EM (bwdHSetCtx Δ) (.var Δ.length) emAx := by
        have hlook := cicS_lookup_emAx (bwdHSetCtx Δ)
        rw [bwdHSetCtx_length] at hlook; exact .var hlook
      exact cicS_mkLemTerm_typed hem (bwdHSet_sound hA)
    | .ac hA hB _ _ hh =>
      exact cicS_acTerm_typed (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound hh)
    | .conv ht hAB => exact .conv (bwdHSet_sound ht) (bwdHSet_conv_sound hAB)

  theorem bwdHSet_conv_sound {Δ : CcttHSet.HCtx} {t u B : CcttHSet.HTerm}
      (h : CcttHSet.ConvH Δ t u B) :
      DefConvS_EM (bwdHSetCtx Δ) (bwdHSet Δ.length t) (bwdHSet Δ.length u) (bwdHSet Δ.length B) := by
    match h with
    | .refl ht => exact .refl (bwdHSet_sound ht)
    | .symm h1 => exact .symm (bwdHSet_conv_sound h1)
    | .trans h1 h2 => exact .trans (bwdHSet_conv_sound h1) (bwdHSet_conv_sound h2)
    | .conv_ty h1 hAB => exact .conv_ty (bwdHSet_conv_sound h1) (bwdHSet_conv_sound hAB)
    | .beta_pi hA hB hb ha =>
      have hr := CicS.DefConvS.beta_pi (bwdHSet_sound hA) (bwdHSet_sound hB)
        (bwdHSet_sound hb) (bwdHSet_sound ha)
      dsimp only [List.length_cons] at hr
      rw [← bwdHSet_subst0, ← bwdHSet_subst0] at hr; exact hr
    | .beta_fst hA hB ha hb =>
      have hb' := bwdHSet_sound hb; rw [bwdHSet_subst0] at hb'
      exact .beta_fst (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound ha) hb'
    | .beta_snd hA hB ha hb =>
      have hb' := bwdHSet_sound hb; rw [bwdHSet_subst0] at hb'
      have hr := CicS.DefConvS.beta_snd (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound ha) hb'
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .beta_proj1 hA ha => exact .beta_proj1 (bwdHSet_sound hA) (bwdHSet_sound ha)
    | .beta_bool_true hC ht hf =>
      have ht' := bwdHSet_sound ht; rw [bwdHSet_subst0] at ht'
      have hf' := bwdHSet_sound hf; rw [bwdHSet_subst0] at hf'
      have hr := CicS.DefConvS.beta_bool_true (bwdHSet_sound hC) ht' hf'
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .beta_bool_false hC ht hf =>
      have ht' := bwdHSet_sound ht; rw [bwdHSet_subst0] at ht'
      have hf' := bwdHSet_sound hf; rw [bwdHSet_subst0] at hf'
      have hr := CicS.DefConvS.beta_bool_false (bwdHSet_sound hC) ht' hf'
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .beta_nat_zero hC hz hs =>
      have hz' := bwdHSet_sound hz; rw [bwdHSet_subst0] at hz'
      have hs' := bwdHSet_sound hs
      dsimp only [bwdHSet] at hs'; rw [bwdHSet_natStepTarget] at hs'
      have hr := CicS.DefConvS.beta_nat_zero (bwdHSet_sound hC) hz' hs'
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .beta_nat_succ hC hz hs hn =>
      have hz' := bwdHSet_sound hz; rw [bwdHSet_subst0] at hz'
      have hs' := bwdHSet_sound hs
      dsimp only [bwdHSet] at hs'; rw [bwdHSet_natStepTarget] at hs'
      have hr := CicS.DefConvS.beta_nat_succ (bwdHSet_sound hC) hz' hs' (bwdHSet_sound hn)
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .pi_eta hA hB hf =>
      have hr := CicS.DefConvS.pi_eta (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound hf)
      dsimp only [bwdHSet]; rw [bwdHSet_shift, if_pos (Nat.zero_lt_succ Δ.length)]; exact hr
    | .sigma_eta hA hB hp =>
      exact .sigma_eta (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_sound hp)
    | .rec1_eta hA hr => exact .rec1_eta (bwdHSet_sound hA) (bwdHSet_sound hr)
    | .empty_eta hu hv => exact .empty_irrel (bwdHSet_sound hu) (bwdHSet_sound hv)
    | .path_irrel _ hA ha hb hp hq =>
      exact .prf_irrel (.eq (bwdHSet_sound hA) (bwdHSet_sound ha) (bwdHSet_sound hb))
        (bwdHSet_sound hp) (bwdHSet_sound hq)
    | .trunc_irrel hA hu hv =>
      exact .prf_irrel (.nonempty (bwdHSet_sound hA)) (bwdHSet_sound hu) (bwdHSet_sound hv)
    | .cong_pi hA hB => exact .cong_pi (bwdHSet_conv_sound hA) (bwdHSet_conv_sound hB)
    | .cong_sigma hA hB => exact .cong_sigma (bwdHSet_conv_sound hA) (bwdHSet_conv_sound hB)
    | .cong_rec1 hA => exact .cong_rec1 (bwdHSet_conv_sound hA)
    | .cong_app hA hB hf ha =>
      have hr := CicS.DefConvS.cong_app (bwdHSet_sound hA) (bwdHSet_sound hB)
        (bwdHSet_conv_sound hf) (bwdHSet_conv_sound ha)
      exact (bwdHSet_subst0 Δ.length _ _).symm ▸ hr
    | .cong_lam hA hB hb =>
      exact .cong_lam (bwdHSet_sound hA) (bwdHSet_sound hB) (bwdHSet_conv_sound hb)
    | .cong_mkRec1 hA ha =>
      exact .cong_mkRec1 (bwdHSet_sound hA) (bwdHSet_conv_sound ha)
end

/-! ## Part 4: Theorem 3b — Reverse hSet Soundness & Coded-vs.-Tagged Model Invariance -/

/-- Terms/propositions free of explicit universe codes `.type u` and the tagged empty type
    `.empty2` (encompassing universe-free algebraic and set-theoretic terms in `CicS`).
    Every `NoUnivOrEmpty2` term evaluates to the exact same set in the extensional coded
    ZFC model (`td = false`, where `Empty1 = Empty2`) and the tagged intensional ZFC model
    (`td = true`, where `Empty1 ≠ Empty2`). -/
def NoUnivOrEmpty2 : CicS.Term → Prop
  | .type _ | .empty2 | .empty2Rec _ _ => False
  | .var _ | .prop | .pTrue | .pFalse | .prfTrue | .empty | .empty1
  | .unit | .unitTT | .bool | .btrue | .bfalse | .nat | .nzero => True
  | .prf a | .nsucc a | .fst a | .snd a | .rec1 a | .mkRec1 a | .proj1 a | .nonempty a => NoUnivOrEmpty2 a
  | .pForall a b | .prfFalseElim a b | .pForallLam a b | .emptyRec a b | .empty1Rec a b
  | .pi a b | .lam a b | .app a b | .sigma a b | .pair a b | .refl a b
  | .quot a b | .nonemptyIntro a b | .choice a b => NoUnivOrEmpty2 a ∧ NoUnivOrEmpty2 b
  | .eq a b c | .quotMk a b c | .acc a b c => NoUnivOrEmpty2 a ∧ NoUnivOrEmpty2 b ∧ NoUnivOrEmpty2 c
  | .pForallApp a b c d | .propext a b c d | .boolRec a b c d | .natRec a b c d
  | .accIntro a b c d => NoUnivOrEmpty2 a ∧ NoUnivOrEmpty2 b ∧ NoUnivOrEmpty2 c ∧ NoUnivOrEmpty2 d
  | .quotSound a b c d e => NoUnivOrEmpty2 a ∧ NoUnivOrEmpty2 b ∧ NoUnivOrEmpty2 c ∧ NoUnivOrEmpty2 d ∧ NoUnivOrEmpty2 e
  | .eqRec a b c d e f | .quotLift a b c d e f | .accRec a b c d e f =>
      NoUnivOrEmpty2 a ∧ NoUnivOrEmpty2 b ∧ NoUnivOrEmpty2 c ∧ NoUnivOrEmpty2 d ∧ NoUnivOrEmpty2 e ∧ NoUnivOrEmpty2 f

theorem eval_noUnivOrEmpty2_eq : ∀ {t : CicS.Term} (ρ : Nat → NonConservativity.W),
    NoUnivOrEmpty2 t → NonConservativity.eval false ρ t = NonConservativity.eval true ρ t := by
  intro t
  induction t with
  | type _ | empty2 | empty2Rec _ _ => intro _ h; exact False.elim h
  | var _ | prop | pTrue | pFalse | prfTrue | empty | empty1
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => intro _ _; rfl
  | prf _ ih | nsucc _ ih | fst _ ih | snd _ ih | rec1 _ ih | mkRec1 _ ih
  | proj1 _ ih | nonempty _ ih =>
    intro ρ h; dsimp only [NonConservativity.eval]; rw [ih ρ h]
  | prfFalseElim _ _ _ _ | pForallLam _ _ _ _ | emptyRec _ _ _ _ | empty1Rec _ _ _ _
  | refl _ _ _ _ | nonemptyIntro _ _ _ _ => intro _ _; rfl
  | pForallApp _ _ _ _ _ _ _ _ | propext _ _ _ _ _ _ _ _
  | quotSound _ _ _ _ _ _ _ _ _ _ | accIntro _ _ _ _ _ _ _ _ => intro _ _; rfl
  | pForall A P ih1 ih2 =>
    intro ρ ⟨h1, h2⟩; dsimp only [NonConservativity.eval]
    rw [ih1 ρ h1]
    have hiff : (∀ x, IterSet.V.mem x (NonConservativity.carrierOf (NonConservativity.eval true ρ A)) →
          NonConservativity.eval false (NonConservativity.envCons x ρ) P = NonConservativity.v1) ↔
        (∀ x, IterSet.V.mem x (NonConservativity.carrierOf (NonConservativity.eval true ρ A)) →
          NonConservativity.eval true (NonConservativity.envCons x ρ) P = NonConservativity.v1) :=
      ⟨fun hall x hx => (ih2 (NonConservativity.envCons x ρ) h2) ▸ hall x hx,
       fun hall x hx => (ih2 (NonConservativity.envCons x ρ) h2).symm ▸ hall x hx⟩
    rw [propext hiff]
  | pi _ _ ih1 ih2 =>
    intro ρ ⟨h1, h2⟩; dsimp only [NonConservativity.eval]; rw [ih1 ρ h1]
    apply congrArg (fun X => NonConservativity.mkTy X false)
    apply NonConservativity.vPi_ext; intro x _
    exact congrArg NonConservativity.carrierOf (ih2 (NonConservativity.envCons x ρ) h2)
  | lam _ b ih1 ih2 =>
    intro ρ ⟨h1, h2⟩; dsimp only [NonConservativity.eval]; rw [ih1 ρ h1]
    have hb : (fun x => NonConservativity.eval false (NonConservativity.envCons x ρ) b) =
        (fun x => NonConservativity.eval true (NonConservativity.envCons x ρ) b) :=
      funext fun x => ih2 (NonConservativity.envCons x ρ) h2
    rw [hb]
  | sigma _ _ ih1 ih2 =>
    intro ρ ⟨h1, h2⟩; dsimp only [NonConservativity.eval]; rw [ih1 ρ h1]
    apply congrArg (fun X => NonConservativity.mkTy X false)
    apply NonConservativity.vSigma_ext; intro x _
    exact congrArg NonConservativity.carrierOf (ih2 (NonConservativity.envCons x ρ) h2)
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | quot _ _ ih1 ih2 =>
    intro ρ ⟨h1, h2⟩; dsimp only [NonConservativity.eval]; rw [ih1 ρ h1, ih2 ρ h2]
  | choice _ _ ih1 _ =>
    intro ρ ⟨h1, _⟩; dsimp only [NonConservativity.eval]; rw [ih1 ρ h1]
  | eq _ _ _ _ ih2 ih3 =>
    intro ρ ⟨_, h2, h3⟩; dsimp only [NonConservativity.eval]; rw [ih2 ρ h2, ih3 ρ h3]
  | quotMk _ _ _ ih1 ih2 ih3 | acc _ _ _ ih1 ih2 ih3 =>
    intro ρ ⟨h1, h2, h3⟩; dsimp only [NonConservativity.eval]; rw [ih1 ρ h1, ih2 ρ h2, ih3 ρ h3]
  | boolRec _ _ _ _ _ ih2 ih3 ih4 | natRec _ _ _ _ _ ih2 ih3 ih4 =>
    intro ρ ⟨_, h2, h3, h4⟩; dsimp only [NonConservativity.eval]; rw [ih2 ρ h2, ih3 ρ h3, ih4 ρ h4]
  | eqRec _ _ _ _ _ _ _ _ _ _ _ ih6 =>
    intro ρ ⟨_, _, _, _, _, h6⟩; dsimp only [NonConservativity.eval]; rw [ih6 ρ h6]
  | quotLift _ _ _ _ _ _ _ _ _ ih4 _ ih6 =>
    intro ρ ⟨_, _, _, h4, _, h6⟩; dsimp only [NonConservativity.eval]; rw [ih4 ρ h4, ih6 ρ h6]
  | accRec _ _ _ _ _ _ ih1 ih2 _ ih4 _ ih6 =>
    intro ρ ⟨h1, h2, _, h4, _, h6⟩; dsimp only [NonConservativity.eval]
    rw [ih1 ρ h1, ih2 ρ h2, ih4 ρ h4, ih6 ρ h6]

/-- **Theorem 3b (`reverseSoundness_and_modelInvariance`):**
    Honest statement of the positive counterpart to Theorem 3a:
    1. **Reverse hSet soundness:** Every closed `CcttHSet` proposition `ψ` provable in
       `CcttHSet` translates to a closed proof of `bwdHSet 0 ψ` in `CicS + em`.
    2. **Coded-vs.-tagged model invariance:** Every `NoUnivOrEmpty2` proposition `P` has
       identical truth value in the extensional coded ZFC model (`td = false`, where
       `Empty1 = Empty2`) and the intensional tagged ZFC model (`td = true`, where
       `Empty1 ≠ Empty2`) — contrasting directly with `NonConservativity.emptyEqProp`
       which separates the two models.
    (Note: this theorem does NOT assert full syntactic conservativity
    `CcttS ⊢ fwdS φ → CicS ⊢ φ`, which would also need to rule out impredicative
    Leibniz-style type-indistinguishability predicates over `Type u → Prop`.) -/
theorem reverseSoundness_and_modelInvariance :
    (∀ ψ : CcttHSet.HTerm,
      (∃ e, CcttHSet.HasTypeH [] e ψ) → ∃ t, HasTypeS_EM [] t (bwdHSet 0 ψ)) ∧
    (∀ (P : CicS.Term) (ρ : Nat → NonConservativity.W),
      NoUnivOrEmpty2 P →
      (NonConservativity.eval false ρ P = NonConservativity.v1 ↔
       NonConservativity.eval true ρ P = NonConservativity.v1)) ∧
    (NonConservativity.eval false (fun _ => IterSet.V.empty) NonConservativity.emptyEqProp = NonConservativity.v1 ∧
     NonConservativity.eval true  (fun _ => IterSet.V.empty) NonConservativity.emptyEqProp ≠ NonConservativity.v1) := by
  refine ⟨fun ψ ⟨e, he⟩ => ⟨bwdHSet 0 e, bwdHSet_sound he⟩, ?_, ?_⟩
  · intro P ρ hP
    rw [eval_noUnivOrEmpty2_eq ρ hP]
  · refine ⟨?_, ?_⟩
    · dsimp only [NonConservativity.emptyEqProp, NonConservativity.eval]
      exact if_pos rfl
    · dsimp only [NonConservativity.emptyEqProp, NonConservativity.eval]
      have hne : NonConservativity.mkTy IterSet.V.empty false ≠
          NonConservativity.mkTy IterSet.V.empty true := by
        intro hc
        have htag := congrArg NonConservativity.kSnd hc
        rw [NonConservativity.mkTy, NonConservativity.mkTy,
            NonConservativity.kSnd_kpair, NonConservativity.kSnd_kpair] at htag
        exact NonConservativity.v0_ne_v1 htag
      rw [if_neg hne]
      exact NonConservativity.v0_ne_v1

/-! ## Part 5: Theorem 6b — Strict Separation of Stratum `H` (`homotopy_obstruction`) -/

namespace CcttH

/-- Minimal Stratum `H` cubical calculus extending `Path`/`Empty`/arrow with the
    homotopical circle `S¹` (`circle : Type 0`, `base`, `loop`, and `loopNeRefl`). -/
inductive Term : Type where
  | type       : Nat → Term
  | empty      : Term
  | arrow      : Term → Term → Term
  | path       : Term → Term → Term → Term
  | refl       : Term → Term → Term
  | circle     : Term
  | base       : Term
  | loop       : Term
  | loopNeRefl : Term
deriving DecidableEq

inductive HasType : Term → Term → Prop where
  | circle     : HasType .circle (.type 0)
  | base       : HasType .base .circle
  | loop       : HasType .loop (.path .circle .base .base)
  | loopNeRefl :
      HasType .loopNeRefl
        (.arrow (.path (.path .circle .base .base) .loop (.refl .circle .base)) .empty)

end CcttH

/-- An equality-preserving translation `Φ : CcttH.Term → CicS.Term` mapping `Path` to `Eq`,
    `refl` to `refl`, `arrow` to `CicS.arrow`, `empty` to `empty`, and `type 0` to `type 0`. -/
structure EqPreservingTrans (Φ : CcttH.Term → CicS.Term) : Prop where
  pres_type0 : Φ (.type 0) = .type 0
  pres_empty : Φ .empty = .empty
  pres_arrow : ∀ A B, Φ (.arrow A B) = CicS.arrow (Φ A) (Φ B)
  pres_path  : ∀ A a b, Φ (.path A a b) = .prf (.eq (Φ A) (Φ a) (Φ b))
  pres_refl  : ∀ A a, Φ (.refl A a) = .refl (Φ A) (Φ a)

/-- **Theorem 6b (Part 1 — Unbounded `CicS` Collapse):**
    Any equality-preserving, typing-preserving translation `Φ : CcttH → CicS` collapses
    `CicS` to inconsistency (`∃ t, CicS.HasTypeS [] t .empty`), because `CicS` proves
    UIP (`cicS_uip`) for every `Eq`! -/
theorem homotopy_obstruction_cicS (Φ : CcttH.Term → CicS.Term)
    (hEq : EqPreservingTrans Φ)
    (hSound : ∀ e B, CcttH.HasType e B → CicS.HasTypeS [] (Φ e) (Φ B)) :
    ∃ t : CicS.Term, CicS.HasTypeS [] t .empty := by
  have hS1 : CicS.HasTypeS [] (Φ .circle) (.type 0) :=
    hEq.pres_type0 ▸ hSound .circle (.type 0) .circle
  have hBase : CicS.HasTypeS [] (Φ .base) (Φ .circle) :=
    hSound .base .circle .base
  have hLoop : CicS.HasTypeS [] (Φ .loop) (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) :=
    hEq.pres_path .circle .base .base ▸ hSound .loop _ .loop
  have hRefl : CicS.HasTypeS [] (.refl (Φ .circle) (Φ .base))
      (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) :=
    .refl hS1 hBase
  have hUip : CicS.HasTypeS []
      (.refl (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) (Φ .loop))
      (.prf (.eq (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) (Φ .loop) (.refl (Φ .circle) (Φ .base)))) :=
    cicS_uip hS1 hBase hBase hLoop hRefl
  have hNe : CicS.HasTypeS [] (Φ .loopNeRefl)
      (CicS.arrow
        (.prf (.eq (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) (Φ .loop) (.refl (Φ .circle) (Φ .base))))
        .empty) := by
    have h := hSound .loopNeRefl _ .loopNeRefl
    rw [hEq.pres_arrow, hEq.pres_path, hEq.pres_path, hEq.pres_refl, hEq.pres_empty] at h
    exact h
  have hDom : CicS.HasTypeS []
      (.prf (.eq (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) (Φ .loop) (.refl (Φ .circle) (Φ .base))))
      (.type 0) :=
    .prf (.eq (.prf (.eq hS1 hBase hBase)) hLoop hRefl)
  exact ⟨.app (Φ .loopNeRefl) (.refl (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) (Φ .loop)),
         .app hDom .empty hNe hUip⟩

private theorem memSem_of_ne_type1 {td : Bool} {ρ : Nat → NonConservativity.W}
    {t A : CicS.Term} (hne : A ≠ .type 1) (h : NonConservativity.MemSem td ρ t A) :
    IterSet.V.mem (NonConservativity.eval td ρ t) (NonConservativity.carrierOf (NonConservativity.eval td ρ A)) := by
  unfold NonConservativity.MemSem at h
  rw [if_neg hne] at h
  exact h

/-- **Theorem 6b (Part 2 — Unconditional Impossibility for Level-Bounded `CicS`):**
    There is **no** equality-preserving, typing-preserving translation
    `Φ : CcttH → HasTypeS1` (covering `S¹ : Type 0` and all of `Prop : Type 0 : Type 1`)!
    Proved unconditionally using the `IterSet.V.{1}` soundness model of `NonConservativity`. -/
theorem homotopy_obstruction (Φ : CcttH.Term → CicS.Term)
    (hEq : EqPreservingTrans Φ)
    (hSound : ∀ e B, CcttH.HasType e B → NonConservativity.HasTypeS1 [] (Φ e) (Φ B)) :
    False := by
  let ρ : Nat → NonConservativity.W := fun _ => IterSet.V.empty
  have hΓ : NonConservativity.WfCtx1 [] := fun _ _ h => by cases h
  have hρ : NonConservativity.EnvOk false ρ [] := fun _ _ h => by cases h
  have hLoop : NonConservativity.HasTypeS1 [] (Φ .loop)
      (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) :=
    hEq.pres_path .circle .base .base ▸ hSound .loop _ .loop
  have hNe : NonConservativity.HasTypeS1 [] (Φ .loopNeRefl)
      (CicS.arrow
        (.prf (.eq (.prf (.eq (Φ .circle) (Φ .base) (Φ .base))) (Φ .loop) (.refl (Φ .circle) (Φ .base))))
        .empty) := by
    have h := hSound .loopNeRefl _ .loopNeRefl
    rw [hEq.pres_arrow, hEq.pres_path, hEq.pres_path, hEq.pres_refl, hEq.pres_empty] at h
    exact h
  -- Evaluate `Φ .loop` and `Φ .loopNeRefl` in the ZFC model `td = false`:
  have hLoopM := memSem_of_ne_type1 (by intro hc; cases hc)
    (NonConservativity.soundness_vmodel false hLoop hΓ hρ)
  have hNeM := memSem_of_ne_type1 (by intro hc; cases hc)
    (NonConservativity.soundness_vmodel false hNe hΓ hρ)
  -- Since `Φ .loop : prf (eq ...)`, its denotation in `V.{1}` is `v0` (proof irrelevance!)
  dsimp only [NonConservativity.eval] at hLoopM
  rw [NonConservativity.carrierOf_mkTy] at hLoopM
  have hLoopV0 : NonConservativity.eval false ρ (Φ .loop) = NonConservativity.v0 := by
    unfold NonConservativity.vPrfSet at hLoopM
    rw [if_pos rfl, if_pos rfl] at hLoopM
    exact NonConservativity.mem_vUnitSet.mp hLoopM
  -- Meanwhile `refl` also evaluates to `v0`, so `eval false ρ (Φ .loop) = eval false ρ (refl ...)`!
  dsimp only [CicS.arrow, NonConservativity.eval] at hNeM
  rw [NonConservativity.carrierOf_mkTy, NonConservativity.mem_vPi_iff] at hNeM
  rcases hNeM with ⟨g, hg, _⟩
  have hv0Mem : IterSet.V.mem NonConservativity.v0
      (NonConservativity.carrierOf
        (NonConservativity.mkTy
          (NonConservativity.vPrfSet
            (letI := Classical.propDecidable
             if NonConservativity.eval false ρ (Φ .loop) = NonConservativity.v0
             then NonConservativity.v1 else NonConservativity.v0))
          false)) := by
    rw [NonConservativity.carrierOf_mkTy, if_pos hLoopV0]
    unfold NonConservativity.vPrfSet
    rw [if_pos rfl, NonConservativity.mem_vUnitSet]
  have hEmptyMem := hg NonConservativity.v0 hv0Mem
  rw [NonConservativity.eval_shift] at hEmptyMem
  dsimp only [NonConservativity.eval] at hEmptyMem
  rw [NonConservativity.carrierOf_mkTy] at hEmptyMem
  exact IterSet.V.not_mem_empty _ hEmptyMem

end ReverseHSet
end CicCubical
