/-!
# Source Core Calculus `CicL` (Stratum L: Pure Dependent Logic in CIC)

De Bruijn formalization of the Stratum L fragment of the Calculus of Inductive
Constructions:
- Predicative universes `Type u : Type (u + 1)`
- Strict proposition universe `Prop : Type 0` (`pTrue`, `pFalse`, `propRec`)
  with proof decoding `prf p : Type 0` and judgmental proof irrelevance
- Empty proposition `empty` (`False`) with large elimination and judgmental
  proof irrelevance
- Algebraic / inductive data types `unit`, `bool`, `nat` with dependent
  eliminators
- Dependent products `pi` (with β/η), dependent pairs `sigma` (with β/η),
  1-field η-records `rec1` (with β/η)
- Propositional equality `eq` with `refl`, `eqRec` (transport), and `uip`
  (uniqueness of identity proofs)

Zero external dependencies; purely constructive (zero axioms).
-/

namespace CicCubical
namespace CicL

/-- De Bruijn terms of Stratum L CIC. -/
inductive Term : Type
  | var (x : Nat)
  | type (u : Nat)
  | prop
  | pTrue
  | pFalse
  | propRec (C t f p : Term)
  | prf (p : Term)
  | prfTrue
  | prfFalseElim (C h : Term)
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
  | eq (A a b : Term)
  | refl (A a : Term)
  | eqRec (A P a b q u : Term)
  | uip (A a b p q : Term)
  deriving DecidableEq, Repr

/-- Typing context: index 0 is the head of the list. -/
abbrev Ctx := List Term

/-- Lift a variable renaming under one binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Apply a renaming to a term. -/
def ren (ρ : Nat → Nat) : Term → Term
  | .var x => .var (ρ x)
  | .type u => .type u
  | .prop => .prop
  | .pTrue => .pTrue
  | .pFalse => .pFalse
  | .propRec C t f p => .propRec (ren (liftRen ρ) C) (ren ρ t) (ren ρ f) (ren ρ p)
  | .prf p => .prf (ren ρ p)
  | .prfTrue => .prfTrue
  | .prfFalseElim C h => .prfFalseElim (ren ρ C) (ren ρ h)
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
  | .eq A a b => .eq (ren ρ A) (ren ρ a) (ren ρ b)
  | .refl A a => .refl (ren ρ A) (ren ρ a)
  | .eqRec A P a b q u =>
      .eqRec (ren ρ A) (ren (liftRen ρ) P) (ren ρ a) (ren ρ b) (ren ρ q) (ren ρ u)
  | .uip A a b p q => .uip (ren ρ A) (ren ρ a) (ren ρ b) (ren ρ p) (ren ρ q)

/-- Shift all free variables up by 1. -/
def shift (t : Term) : Term := ren (· + 1) t

/-- Lift a parallel substitution under one binder. -/
def liftSub (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift (σ n)

/-- Apply a parallel substitution to a term. -/
def subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .type u => .type u
  | .prop => .prop
  | .pTrue => .pTrue
  | .pFalse => .pFalse
  | .propRec C t f p => .propRec (subst (liftSub σ) C) (subst σ t) (subst σ f) (subst σ p)
  | .prf p => .prf (subst σ p)
  | .prfTrue => .prfTrue
  | .prfFalseElim C h => .prfFalseElim (subst σ C) (subst σ h)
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
  | .eq A a b => .eq (subst σ A) (subst σ a) (subst σ b)
  | .refl A a => .refl (subst σ A) (subst σ a)
  | .eqRec A P a b q u =>
      .eqRec (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ b) (subst σ q) (subst σ u)
  | .uip A a b p q => .uip (subst σ A) (subst σ a) (subst σ b) (subst σ p) (subst σ q)

/-- Single substitution of `a` for variable 0. -/
def sub0 (a : Term) : Nat → Term
  | 0 => a
  | n + 1 => .var n

def subst0 (a b : Term) : Term := subst (sub0 a) b

/-- Target motive `C[succ k]` in the step branch of `natRec` (with `var 0 = ih`, `var 1 = k`). -/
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
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ihC (liftRen_ext h), iht h, ihf h, ihp h]
  | prf p ihp => dsimp only [ren]; rw [ihp h]
  | prfTrue => rfl
  | prfFalseElim C h' ihC ihh => dsimp only [ren]; rw [ihC h, ihh h]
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
  | eq A a b ihA iha ihb => dsimp only [ren]; rw [ihA h, iha h, ihb h]
  | refl A a ihA iha => dsimp only [ren]; rw [ihA h, iha h]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren]; rw [ihA h, ihP (liftRen_ext h), iha h, ihb h, ihq h, ihu h]
  | uip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [ren]; rw [ihA h, iha h, ihb h, ihp h, ihq h]

theorem liftRen_id : ∀ x, liftRen id x = id x
  | 0 => rfl
  | _ + 1 => rfl

theorem ren_id : ∀ t, ren id t = t := by
  intro t
  induction t with
  | var x => rfl
  | type u => rfl
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ren_ext liftRen_id, ihC, iht, ihf, ihp]
  | prf p ihp => dsimp only [ren]; rw [ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh => dsimp only [ren]; rw [ihC, ihh]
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
  | eq A a b ihA iha ihb => dsimp only [ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [ren]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren]; rw [ihA, ren_ext liftRen_id, ihP, iha, ihb, ihq, ihu]
  | uip A a b p q ihA iha ihb ihp ihq =>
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
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ihC, ren_ext (liftRen_comp ρ₁ ρ₂), iht, ihf, ihp]
  | prf p ihp => dsimp only [ren]; rw [ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh => dsimp only [ren]; rw [ihC, ihh]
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
  | eq A a b ihA iha ihb => dsimp only [ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [ren]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren]; rw [ihA, ihP, ren_ext (liftRen_comp ρ₁ ρ₂), iha, ihb, ihq, ihu]
  | uip A a b p q ihA iha ihb ihp ihq =>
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
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [ihC (liftSub_ext h), iht h, ihf h, ihp h]
  | prf p ihp => dsimp only [subst]; rw [ihp h]
  | prfTrue => rfl
  | prfFalseElim C h' ihC ihh => dsimp only [subst]; rw [ihC h, ihh h]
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
  | eq A a b ihA iha ihb => dsimp only [subst]; rw [ihA h, iha h, ihb h]
  | refl A a ihA iha => dsimp only [subst]; rw [ihA h, iha h]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst]; rw [ihA h, ihP (liftSub_ext h), iha h, ihb h, ihq h, ihu h]
  | uip A a b p q ihA iha ihb ihp ihq =>
    dsimp only [subst]; rw [ihA h, iha h, ihb h, ihp h, ihq h]

theorem liftSub_var : ∀ x, liftSub Term.var x = .var x
  | 0 => rfl
  | _ + 1 => rfl

theorem subst_id : ∀ t, subst Term.var t = t := by
  intro t
  induction t with
  | var x => rfl
  | type u => rfl
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [subst_ext liftSub_var, ihC, iht, ihf, ihp]
  | prf p ihp => dsimp only [subst]; rw [ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh => dsimp only [subst]; rw [ihC, ihh]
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
  | eq A a b ihA iha ihb => dsimp only [subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [subst]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst]; rw [ihA, subst_ext liftSub_var, ihP, iha, ihb, ihq, ihu]
  | uip A a b p q ihA iha ihb ihp ihq =>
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
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [subst, ren]; rw [ihC, subst_ext (liftSub_ren ρ σ), iht, ihf, ihp]
  | prf p ihp => dsimp only [subst, ren]; rw [ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh => dsimp only [subst, ren]; rw [ihC, ihh]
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
  | eq A a b ihA iha ihb => dsimp only [subst, ren]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [subst, ren]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst, ren]; rw [ihA, ihP, subst_ext (liftSub_ren ρ σ), iha, ihb, ihq, ihu]
  | uip A a b p q ihA iha ihb ihp ihq =>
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
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_comp_ren σ ρ), iht, ihf, ihp]
  | prf p ihp => dsimp only [ren, subst]; rw [ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh => dsimp only [ren, subst]; rw [ihC, ihh]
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
  | eq A a b ihA iha ihb => dsimp only [ren, subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [ren, subst]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [ren, subst]; rw [ihA, ihP, subst_ext (liftSub_comp_ren σ ρ), iha, ihb, ihq, ihu]
  | uip A a b p q ihA iha ihb ihp ihq =>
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
  | prop => rfl
  | pTrue => rfl
  | pFalse => rfl
  | propRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [ihC, subst_ext (liftSub_comp σ₁ σ₂), iht, ihf, ihp]
  | prf p ihp => dsimp only [subst]; rw [ihp]
  | prfTrue => rfl
  | prfFalseElim C h ihC ihh => dsimp only [subst]; rw [ihC, ihh]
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
  | eq A a b ihA iha ihb => dsimp only [subst]; rw [ihA, iha, ihb]
  | refl A a ihA iha => dsimp only [subst]; rw [ihA, iha]
  | eqRec A P a b q u ihA ihP iha ihb ihq ihu =>
    dsimp only [subst]; rw [ihA, ihP, subst_ext (liftSub_comp σ₁ σ₂), iha, ihb, ihq, ihu]
  | uip A a b p q ihA iha ihb ihp ihq =>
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

/-! ### Typing (`HasType`) and Typed Conversion (`Conv`) -/

/-- Syntactic Stratum-L hSet predicate for `CicL`: holds for algebraic/decidable types,
    strict propositions `prop`/`prf`, `eq` of hSets, and closure under `Π`, `Σ`, `rec1` —
    explicitly **excluding** universes `.type u`! -/
inductive IsHSetL : Term → Prop where
  | prop  : IsHSetL .prop
  | prf {p} : IsHSetL (.prf p)
  | empty : IsHSetL .empty
  | unit  : IsHSetL .unit
  | bool  : IsHSetL .bool
  | nat   : IsHSetL .nat
  | pi {A B} : IsHSetL B → IsHSetL (.pi A B)
  | sigma {A B} : IsHSetL A → IsHSetL B → IsHSetL (.sigma A B)
  | rec1 {A} : IsHSetL A → IsHSetL (.rec1 A)
  | eq {A a b} : IsHSetL A → IsHSetL (.eq A a b)

theorem IsHSetL.ren {ρ : Nat → Nat} {A : Term} (h : IsHSetL A) : IsHSetL (CicL.ren ρ A) := by
  induction h generalizing ρ with
  | prop => exact .prop
  | prf => exact .prf
  | empty => exact .empty
  | unit => exact .unit
  | bool => exact .bool
  | nat => exact .nat
  | pi _ ihB => exact .pi (ihB (ρ := liftRen ρ))
  | sigma _ _ ihA ihB => exact .sigma (ihA (ρ := ρ)) (ihB (ρ := liftRen ρ))
  | rec1 _ ihA => exact .rec1 (ihA (ρ := ρ))
  | eq _ ihA => exact .eq (ihA (ρ := ρ))

theorem IsHSetL.subst {σ : Nat → Term} {A : Term} (h : IsHSetL A) : IsHSetL (CicL.subst σ A) := by
  induction h generalizing σ with
  | prop => exact .prop
  | prf => exact .prf
  | empty => exact .empty
  | unit => exact .unit
  | bool => exact .bool
  | nat => exact .nat
  | pi _ ihB => exact .pi (ihB (σ := liftSub σ))
  | sigma _ _ ihA ihB => exact .sigma (ihA (σ := σ)) (ihB (σ := liftSub σ))
  | rec1 _ ihA => exact .rec1 (ihA (σ := σ))
  | eq _ ihA => exact .eq (ihA (σ := σ))

mutual
  inductive HasType : Ctx → Term → Term → Prop
    | var {Γ x A} :
        lookup Γ x = some A →
        HasType Γ (.var x) A
    | type {Γ u} :
        HasType Γ (.type u) (.type (u + 1))
    | prop {Γ} :
        HasType Γ .prop (.type 0)
    | pTrue {Γ} :
        HasType Γ .pTrue .prop
    | pFalse {Γ} :
        HasType Γ .pFalse .prop
    | propRec {Γ C t f p v} :
        HasType (.prop :: Γ) C (.type v) →
        HasType Γ t (subst0 .pTrue C) →
        HasType Γ f (subst0 .pFalse C) →
        HasType Γ p .prop →
        HasType Γ (.propRec C t f p) (subst0 p C)
    | prf {Γ p} :
        HasType Γ p .prop →
        HasType Γ (.prf p) (.type 0)
    | prfTrue {Γ} :
        HasType Γ .prfTrue (.prf .pTrue)
    | prfFalseElim {Γ C h u} :
        HasType Γ C (.type u) →
        HasType Γ h (.prf .pFalse) →
        HasType Γ (.prfFalseElim C h) C
    | empty {Γ} :
        HasType Γ .empty (.type 0)
    | emptyRec {Γ C e u} :
        HasType Γ C (.type u) →
        HasType Γ e .empty →
        HasType Γ (.emptyRec C e) C
    | unit {Γ} :
        HasType Γ .unit (.type 0)
    | unitTT {Γ} :
        HasType Γ .unitTT .unit
    | unitRec {Γ C u x v} :
        HasType (.unit :: Γ) C (.type v) →
        HasType Γ u (subst0 .unitTT C) →
        HasType Γ x .unit →
        HasType Γ (.unitRec C u x) (subst0 x C)
    | bool {Γ} :
        HasType Γ .bool (.type 0)
    | btrue {Γ} :
        HasType Γ .btrue .bool
    | bfalse {Γ} :
        HasType Γ .bfalse .bool
    | boolRec {Γ C t f b v} :
        HasType (.bool :: Γ) C (.type v) →
        HasType Γ t (subst0 .btrue C) →
        HasType Γ f (subst0 .bfalse C) →
        HasType Γ b .bool →
        HasType Γ (.boolRec C t f b) (subst0 b C)
    | nat {Γ} :
        HasType Γ .nat (.type 0)
    | nzero {Γ} :
        HasType Γ .nzero .nat
    | nsucc {Γ n} :
        HasType Γ n .nat →
        HasType Γ (.nsucc n) .nat
    | natRec {Γ C z s n v} :
        HasType (.nat :: Γ) C (.type v) →
        HasType Γ z (subst0 .nzero C) →
        HasType Γ s (.pi .nat (.pi C (natStepTarget C))) →
        HasType Γ n .nat →
        HasType Γ (.natRec C z s n) (subst0 n C)
    | pi {Γ A B u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) B (.type v) →
        HasType Γ (.pi A B) (.type (max u v))
    | lam {Γ A b B u} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) b B →
        HasType Γ (.lam A b) (.pi A B)
    | app {Γ f a A B} :
        HasType Γ f (.pi A B) →
        HasType Γ a A →
        HasType Γ (.app f a) (subst0 a B)
    | sigma {Γ A B u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) B (.type v) →
        HasType Γ (.sigma A B) (.type (max u v))
    | pair {Γ A B a b u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) B (.type v) →
        HasType Γ a A →
        HasType Γ b (subst0 a B) →
        HasType Γ (.pair a b) (.sigma A B)
    | fst {Γ p A B} :
        HasType Γ p (.sigma A B) →
        HasType Γ (.fst p) A
    | snd {Γ p A B} :
        HasType Γ p (.sigma A B) →
        HasType Γ (.snd p) (subst0 (.fst p) B)
    | rec1 {Γ A u} :
        HasType Γ A (.type u) →
        HasType Γ (.rec1 A) (.type u)
    | mkRec1 {Γ a A} :
        HasType Γ a A →
        HasType Γ (.mkRec1 a) (.rec1 A)
    | proj1 {Γ r A} :
        HasType Γ r (.rec1 A) →
        HasType Γ (.proj1 r) A
    | eq {Γ A a b u} :
        HasType Γ A (.type u) →
        HasType Γ a A →
        HasType Γ b A →
        HasType Γ (.eq A a b) (.type u)
    | refl {Γ A a u} :
        HasType Γ A (.type u) →
        HasType Γ a A →
        HasType Γ (.refl A a) (.eq A a a)
    | eqRec {Γ A P a b q uTerm u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) P (.type v) →
        HasType Γ a A →
        HasType Γ b A →
        HasType Γ q (.eq A a b) →
        HasType Γ uTerm (subst0 a P) →
        HasType Γ (.eqRec A P a b q uTerm) (subst0 b P)
    | uip {Γ A a b p q u} :
        IsHSetL A →
        HasType Γ A (.type u) →
        HasType Γ a A →
        HasType Γ b A →
        HasType Γ p (.eq A a b) →
        HasType Γ q (.eq A a b) →
        HasType Γ (.uip A a b p q) (.eq (.eq A a b) p q)
    | conv {Γ t A B u} :
        HasType Γ t A →
        Conv Γ A B (.type u) →
        HasType Γ t B

  inductive Conv : Ctx → Term → Term → Term → Prop
    | refl {Γ t A} :
        HasType Γ t A →
        Conv Γ t t A
    | symm {Γ t u A} :
        Conv Γ t u A →
        Conv Γ u t A
    | trans {Γ t u v A} :
        Conv Γ t u A →
        Conv Γ u v A →
        Conv Γ t v A
    | conv_ty {Γ t u A B k} :
        Conv Γ t u A →
        Conv Γ A B (.type k) →
        Conv Γ t u B
    -- β-reductions
    | beta_pi {Γ A b B a u} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) b B →
        HasType Γ a A →
        Conv Γ (.app (.lam A b) a) (subst0 a b) (subst0 a B)
    | beta_fst {Γ A B a b u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) B (.type v) →
        HasType Γ a A →
        HasType Γ b (subst0 a B) →
        Conv Γ (.fst (.pair a b)) a A
    | beta_snd {Γ A B a b u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) B (.type v) →
        HasType Γ a A →
        HasType Γ b (subst0 a B) →
        Conv Γ (.snd (.pair a b)) b (subst0 a B)
    | beta_proj1 {Γ a A} :
        HasType Γ a A →
        Conv Γ (.proj1 (.mkRec1 a)) a A
    | beta_prop_true {Γ C t f v} :
        HasType (.prop :: Γ) C (.type v) →
        HasType Γ t (subst0 .pTrue C) →
        HasType Γ f (subst0 .pFalse C) →
        Conv Γ (.propRec C t f .pTrue) t (subst0 .pTrue C)
    | beta_prop_false {Γ C t f v} :
        HasType (.prop :: Γ) C (.type v) →
        HasType Γ t (subst0 .pTrue C) →
        HasType Γ f (subst0 .pFalse C) →
        Conv Γ (.propRec C t f .pFalse) f (subst0 .pFalse C)
    | beta_unit {Γ C u v} :
        HasType (.unit :: Γ) C (.type v) →
        HasType Γ u (subst0 .unitTT C) →
        Conv Γ (.unitRec C u .unitTT) u (subst0 .unitTT C)
    | beta_bool_true {Γ C t f v} :
        HasType (.bool :: Γ) C (.type v) →
        HasType Γ t (subst0 .btrue C) →
        HasType Γ f (subst0 .bfalse C) →
        Conv Γ (.boolRec C t f .btrue) t (subst0 .btrue C)
    | beta_bool_false {Γ C t f v} :
        HasType (.bool :: Γ) C (.type v) →
        HasType Γ t (subst0 .btrue C) →
        HasType Γ f (subst0 .bfalse C) →
        Conv Γ (.boolRec C t f .bfalse) f (subst0 .bfalse C)
    | beta_nat_zero {Γ C z s v} :
        HasType (.nat :: Γ) C (.type v) →
        HasType Γ z (subst0 .nzero C) →
        HasType Γ s (.pi .nat (.pi C (natStepTarget C))) →
        Conv Γ (.natRec C z s .nzero) z (subst0 .nzero C)
    | beta_nat_succ {Γ C z s n v} :
        HasType (.nat :: Γ) C (.type v) →
        HasType Γ z (subst0 .nzero C) →
        HasType Γ s (.pi .nat (.pi C (natStepTarget C))) →
        HasType Γ n .nat →
        Conv Γ (.natRec C z s (.nsucc n)) (.app (.app s n) (.natRec C z s n)) (subst0 (.nsucc n) C)
    | beta_eq {Γ A P a uTerm u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) P (.type v) →
        HasType Γ a A →
        HasType Γ uTerm (subst0 a P) →
        Conv Γ (.eqRec A P a a (.refl A a) uTerm) uTerm (subst0 a P)
    -- η-rules & CIC judgmental proof irrelevance
    | pi_eta {Γ f A B u} :
        HasType Γ A (.type u) →
        HasType Γ f (.pi A B) →
        Conv Γ f (.lam A (.app (shift f) (.var 0))) (.pi A B)
    | sigma_eta {Γ p A B} :
        HasType Γ p (.sigma A B) →
        Conv Γ p (.pair (.fst p) (.snd p)) (.sigma A B)
    | rec1_eta {Γ r A} :
        HasType Γ r (.rec1 A) →
        Conv Γ r (.mkRec1 (.proj1 r)) (.rec1 A)
    | prf_irrel {Γ p u v} :
        HasType Γ p .prop →
        HasType Γ u (.prf p) →
        HasType Γ v (.prf p) →
        Conv Γ u v (.prf p)
    | empty_irrel {Γ u v} :
        HasType Γ u .empty →
        HasType Γ v .empty →
        Conv Γ u v .empty
    -- Congruences
    | cong_pi {Γ A A' B B' u v} :
        Conv Γ A A' (.type u) →
        Conv (A :: Γ) B B' (.type v) →
        Conv Γ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_lam {Γ A A' b b' B u} :
        Conv Γ A A' (.type u) →
        Conv (A :: Γ) b b' B →
        Conv Γ (.lam A b) (.lam A' b') (.pi A B)
    | cong_app {Γ f f' a a' A B} :
        Conv Γ f f' (.pi A B) →
        Conv Γ a a' A →
        Conv Γ (.app f a) (.app f' a') (subst0 a B)
    | cong_sigma {Γ A A' B B' u v} :
        Conv Γ A A' (.type u) →
        Conv (A :: Γ) B B' (.type v) →
        Conv Γ (.sigma A B) (.sigma A' B') (.type (max u v))
    | cong_pair {Γ A B a a' b b' u v} :
        HasType Γ A (.type u) →
        HasType (A :: Γ) B (.type v) →
        Conv Γ a a' A →
        Conv Γ b b' (subst0 a B) →
        Conv Γ (.pair a b) (.pair a' b') (.sigma A B)
    | cong_fst {Γ p p' A B} :
        Conv Γ p p' (.sigma A B) →
        Conv Γ (.fst p) (.fst p') A
    | cong_snd {Γ p p' A B} :
        Conv Γ p p' (.sigma A B) →
        Conv Γ (.snd p) (.snd p') (subst0 (.fst p) B)
    | cong_rec1 {Γ A A' u} :
        Conv Γ A A' (.type u) →
        Conv Γ (.rec1 A) (.rec1 A') (.type u)
    | cong_mkRec1 {Γ a a' A} :
        Conv Γ a a' A →
        Conv Γ (.mkRec1 a) (.mkRec1 a') (.rec1 A)
    | cong_proj1 {Γ r r' A} :
        Conv Γ r r' (.rec1 A) →
        Conv Γ (.proj1 r) (.proj1 r') A
    | cong_prf {Γ p p'} :
        Conv Γ p p' .prop →
        Conv Γ (.prf p) (.prf p') (.type 0)
    | cong_prfFalseElim {Γ C C' h h' u} :
        Conv Γ C C' (.type u) →
        Conv Γ h h' (.prf .pFalse) →
        Conv Γ (.prfFalseElim C h) (.prfFalseElim C' h') C
    | cong_propRec {Γ C C' t t' f f' p p' v} :
        Conv (.prop :: Γ) C C' (.type v) →
        Conv Γ t t' (subst0 .pTrue C) →
        Conv Γ f f' (subst0 .pFalse C) →
        Conv Γ p p' .prop →
        Conv Γ (.propRec C t f p) (.propRec C' t' f' p') (subst0 p C)
    | cong_emptyRec {Γ C C' e e' u} :
        Conv Γ C C' (.type u) →
        Conv Γ e e' .empty →
        Conv Γ (.emptyRec C e) (.emptyRec C' e') C
    | cong_unitRec {Γ C C' u u' x x' v} :
        Conv (.unit :: Γ) C C' (.type v) →
        Conv Γ u u' (subst0 .unitTT C) →
        Conv Γ x x' .unit →
        Conv Γ (.unitRec C u x) (.unitRec C' u' x') (subst0 x C)
    | cong_boolRec {Γ C C' t t' f f' b b' v} :
        Conv (.bool :: Γ) C C' (.type v) →
        Conv Γ t t' (subst0 .btrue C) →
        Conv Γ f f' (subst0 .bfalse C) →
        Conv Γ b b' .bool →
        Conv Γ (.boolRec C t f b) (.boolRec C' t' f' b') (subst0 b C)
    | cong_nsucc {Γ n n'} :
        Conv Γ n n' .nat →
        Conv Γ (.nsucc n) (.nsucc n') .nat
    | cong_natRec {Γ C C' z z' s s' n n' v} :
        Conv (.nat :: Γ) C C' (.type v) →
        Conv Γ z z' (subst0 .nzero C) →
        Conv Γ s s' (.pi .nat (.pi C (natStepTarget C))) →
        Conv Γ n n' .nat →
        Conv Γ (.natRec C z s n) (.natRec C' z' s' n') (subst0 n C)
    | cong_eq {Γ A A' a a' b b' u} :
        Conv Γ A A' (.type u) →
        Conv Γ a a' A →
        Conv Γ b b' A →
        Conv Γ (.eq A a b) (.eq A' a' b') (.type u)
    | cong_refl {Γ A A' a a' u} :
        Conv Γ A A' (.type u) →
        Conv Γ a a' A →
        Conv Γ (.refl A a) (.refl A' a') (.eq A a a)
    | cong_eqRec {Γ A A' P P' a a' b b' q q' uTerm uTerm' u v} :
        Conv Γ A A' (.type u) →
        Conv (A :: Γ) P P' (.type v) →
        Conv Γ a a' A →
        Conv Γ b b' A →
        Conv Γ q q' (.eq A a b) →
        Conv Γ uTerm uTerm' (subst0 a P) →
        Conv Γ (.eqRec A P a b q uTerm) (.eqRec A' P' a' b' q' uTerm') (subst0 b P)
    | cong_uip {Γ A A' a a' b b' p p' q q' u} :
        IsHSetL A →
        Conv Γ A A' (.type u) →
        Conv Γ a a' A →
        Conv Γ b b' A →
        Conv Γ p p' (.eq A a b) →
        Conv Γ q q' (.eq A a b) →
        Conv Γ (.uip A a b p q) (.uip A' a' b' p' q') (.eq (.eq A a b) p q)
end

/-! ### Admissibility of Renaming (Weakening) and Substitution -/

mutual
  theorem HasType.ren {Γ Δ t A} (h : HasType Γ t A) {ρ : Nat → Nat} (hρ : RenOk ρ Γ Δ) :
      HasType Δ (CicL.ren ρ t) (CicL.ren ρ A) := by
    match h with
    | .var hx => exact .var (hρ _ _ hx)
    | .type => exact .type
    | .prop => exact .prop
    | .pTrue => exact .pTrue
    | .pFalse => exact .pFalse
    | .propRec hC ht hf hp =>
      rw [subst0_ren]
      exact .propRec (hC.ren (renOk_lift hρ .prop))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (hp.ren hρ)
    | .prf hp => exact .prf (hp.ren hρ)
    | .prfTrue => exact .prfTrue
    | .prfFalseElim hC hh => exact .prfFalseElim (hC.ren hρ) (hh.ren hρ)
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
        (by have htmp := hs.ren hρ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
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
    | .eq hA ha hb => exact .eq (hA.ren hρ) (ha.ren hρ) (hb.ren hρ)
    | .refl hA ha => exact .refl (hA.ren hρ) (ha.ren hρ)
    | .eqRec hA hP ha hb hq hu =>
      rw [subst0_ren]
      exact .eqRec (hA.ren hρ) (hP.ren (renOk_lift hρ _)) (ha.ren hρ) (hb.ren hρ) (hq.ren hρ)
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .uip hSet hA ha hb hp hq =>
      exact .uip hSet.ren (hA.ren hρ) (ha.ren hρ) (hb.ren hρ) (hp.ren hρ) (hq.ren hρ)
    | .conv ht hAB => exact .conv (ht.ren hρ) (hAB.ren hρ)

  theorem Conv.ren {Γ Δ t u A} (h : Conv Γ t u A) {ρ : Nat → Nat} (hρ : RenOk ρ Γ Δ) :
      Conv Δ (CicL.ren ρ t) (CicL.ren ρ u) (CicL.ren ρ A) := by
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
    | .beta_prop_true hC ht hf =>
      rw [subst0_ren]
      exact .beta_prop_true (hC.ren (renOk_lift hρ .prop))
        (by have htmp := ht.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hf.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .beta_prop_false hC ht hf =>
      rw [subst0_ren]
      exact .beta_prop_false (hC.ren (renOk_lift hρ .prop))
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
        (by have htmp := hs.ren hρ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
    | .beta_nat_succ hC hz hs hn =>
      rw [subst0_ren]
      exact .beta_nat_succ (hC.ren (renOk_lift hρ .nat))
        (by have htmp := hz.ren hρ; rw [subst0_ren] at htmp; exact htmp)
        (by have htmp := hs.ren hρ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
        (hn.ren hρ)
    | .beta_eq hA hP ha hu =>
      rw [subst0_ren]
      exact .beta_eq (hA.ren hρ) (hP.ren (renOk_lift hρ _)) (ha.ren hρ)
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .pi_eta (f := f) hA hf =>
      have hshift : CicL.ren (liftRen ρ) (shift f) = shift (CicL.ren ρ f) := by
        dsimp only [shift]; rw [ren_comp, ren_comp]
        exact ren_ext (fun _ => rfl) f
      dsimp only [CicL.ren, liftRen]; rw [hshift]; exact Conv.pi_eta (hA.ren hρ) (hf.ren hρ)
    | .sigma_eta hp => exact .sigma_eta (hp.ren hρ)
    | .rec1_eta hr => exact .rec1_eta (hr.ren hρ)
    | .prf_irrel hp hu hv => exact .prf_irrel (hp.ren hρ) (hu.ren hρ) (hv.ren hρ)
    | .empty_irrel hu hv => exact .empty_irrel (hu.ren hρ) (hv.ren hρ)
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
    | .cong_prf hp => exact .cong_prf (hp.ren hρ)
    | .cong_prfFalseElim hC hh => exact .cong_prfFalseElim (hC.ren hρ) (hh.ren hρ)
    | .cong_propRec hC ht hf hp =>
      rw [subst0_ren]
      exact .cong_propRec (hC.ren (renOk_lift hρ .prop))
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
        (by have htmp := hs.ren hρ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [ren_natStepTarget] at htmp; exact htmp)
        (hn.ren hρ)
    | .cong_eq hA ha hb => exact .cong_eq (hA.ren hρ) (ha.ren hρ) (hb.ren hρ)
    | .cong_refl hA ha => exact .cong_refl (hA.ren hρ) (ha.ren hρ)
    | .cong_eqRec hA hP ha hb hq hu =>
      rw [subst0_ren]
      exact .cong_eqRec (hA.ren hρ) (hP.ren (renOk_lift hρ _))
        (ha.ren hρ) (hb.ren hρ) (hq.ren hρ)
        (by have htmp := hu.ren hρ; rw [subst0_ren] at htmp; exact htmp)
    | .cong_uip hSet hA ha hb hp hq =>
      exact .cong_uip hSet.ren (hA.ren hρ) (ha.ren hρ) (hb.ren hρ) (hp.ren hρ) (hq.ren hρ)
end

theorem HasType.weaken {Γ t A B} (h : HasType Γ t A) :
    HasType (B :: Γ) (shift t) (shift A) :=
  h.ren (renOk_shift Γ B)

theorem Conv.weaken {Γ t u A B} (h : Conv Γ t u A) :
    Conv (B :: Γ) (shift t) (shift u) (shift A) :=
  h.ren (renOk_shift Γ B)

def SubstOk (σ : Nat → Term) (Γ Δ : Ctx) : Prop :=
  ∀ x A, lookup Γ x = some A → HasType Δ (σ x) (subst σ A)

theorem substOk_lift {σ : Nat → Term} {Γ Δ : Ctx} (h : SubstOk σ Γ Δ) (A : Term) :
    SubstOk (liftSub σ) (A :: Γ) (subst σ A :: Δ) := by
  intro x T hx
  cases x with
  | zero =>
    simp only [lookup] at hx
    injection hx with hx
    subst hx
    have heq : subst (liftSub σ) (shift A) = shift (subst σ A) := by
      dsimp only [shift]; rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) A
    rw [heq]
    exact .var rfl
  | succ n =>
    simp only [lookup] at hx
    cases hln : lookup Γ n with
    | none => rw [hln] at hx; cases hx
    | some B =>
      rw [hln] at hx
      simp only [Option.map] at hx
      injection hx with hx
      subst hx
      have heq : subst (liftSub σ) (shift B) = shift (subst σ B) := by
        dsimp only [shift]; rw [subst_ren, ren_subst]
        exact subst_ext (fun _ => rfl) B
      rw [heq]
      exact (h n B hln).weaken

theorem substOk_sub0 {Γ a A} (ha : HasType Γ a A) : SubstOk (sub0 a) (A :: Γ) Γ := by
  intro x T hx
  cases x with
  | zero =>
    simp only [lookup] at hx
    injection hx with hx
    subst hx
    have heq : subst (sub0 a) (shift A) = A := subst0_shift a A
    rw [heq]
    exact ha
  | succ n =>
    simp only [lookup] at hx
    cases hln : lookup Γ n with
    | none => rw [hln] at hx; cases hx
    | some B =>
      rw [hln] at hx
      simp only [Option.map] at hx
      injection hx with hx
      subst hx
      have heq : subst (sub0 a) (shift B) = B := subst0_shift a B
      rw [heq]
      exact .var hln

mutual
  theorem HasType.subst {Γ Δ t A} (h : HasType Γ t A) {σ : Nat → Term} (hσ : SubstOk σ Γ Δ) :
      HasType Δ (CicL.subst σ t) (CicL.subst σ A) := by
    match h with
    | .var hx => exact hσ _ _ hx
    | .type => exact .type
    | .prop => exact .prop
    | .pTrue => exact .pTrue
    | .pFalse => exact .pFalse
    | .propRec hC ht hf hp =>
      rw [subst0_subst]
      exact .propRec (hC.subst (substOk_lift hσ .prop))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (hp.subst hσ)
    | .prf hp => exact .prf (hp.subst hσ)
    | .prfTrue => exact .prfTrue
    | .prfFalseElim hC hh => exact .prfFalseElim (hC.subst hσ) (hh.subst hσ)
    | .empty => exact .empty
    | .emptyRec hC he => exact .emptyRec (hC.subst hσ) (he.subst hσ)
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .unitRec hC hu hx =>
      rw [subst0_subst]
      exact .unitRec (hC.subst (substOk_lift hσ .unit))
        (by have htmp := hu.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (hx.subst hσ)
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec hC ht hf hb =>
      rw [subst0_subst]
      exact .boolRec (hC.subst (substOk_lift hσ .bool))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (hb.subst hσ)
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc (hn.subst hσ)
    | .natRec hC hz hs hn =>
      rw [subst0_subst]
      exact .natRec (hC.subst (substOk_lift hσ .nat))
        (by have htmp := hz.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hs.subst hσ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [subst_natStepTarget] at htmp; exact htmp)
        (hn.subst hσ)
    | .pi hA hB => exact .pi (hA.subst hσ) (hB.subst (substOk_lift hσ _))
    | .lam hA hb => exact .lam (hA.subst hσ) (hb.subst (substOk_lift hσ _))
    | .app hf ha =>
      rw [subst0_subst]
      exact .app (hf.subst hσ) (ha.subst hσ)
    | .sigma hA hB => exact .sigma (hA.subst hσ) (hB.subst (substOk_lift hσ _))
    | .pair hA hB ha hb =>
      exact .pair (hA.subst hσ) (hB.subst (substOk_lift hσ _)) (ha.subst hσ)
        (by have htmp := hb.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .fst hp => exact .fst (hp.subst hσ)
    | .snd hp =>
      rw [subst0_subst]
      exact .snd (hp.subst hσ)
    | .rec1 hA => exact .rec1 (hA.subst hσ)
    | .mkRec1 ha => exact .mkRec1 (ha.subst hσ)
    | .proj1 hr => exact .proj1 (hr.subst hσ)
    | .eq hA ha hb => exact .eq (hA.subst hσ) (ha.subst hσ) (hb.subst hσ)
    | .refl hA ha => exact .refl (hA.subst hσ) (ha.subst hσ)
    | .eqRec hA hP ha hb hq hu =>
      rw [subst0_subst]
      exact .eqRec (hA.subst hσ) (hP.subst (substOk_lift hσ _)) (ha.subst hσ) (hb.subst hσ)
        (hq.subst hσ) (by have htmp := hu.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .uip hSet hA ha hb hp hq =>
      exact .uip hSet.subst (hA.subst hσ) (ha.subst hσ) (hb.subst hσ) (hp.subst hσ) (hq.subst hσ)
    | .conv ht hAB => exact .conv (ht.subst hσ) (hAB.subst hσ)

  theorem Conv.subst {Γ Δ t u A} (h : Conv Γ t u A) {σ : Nat → Term} (hσ : SubstOk σ Γ Δ) :
      Conv Δ (CicL.subst σ t) (CicL.subst σ u) (CicL.subst σ A) := by
    match h with
    | .refl ht => exact .refl (ht.subst hσ)
    | .symm h1 => exact .symm (h1.subst hσ)
    | .trans h1 h2 => exact .trans (h1.subst hσ) (h2.subst hσ)
    | .conv_ty h1 h2 => exact .conv_ty (h1.subst hσ) (h2.subst hσ)
    | .beta_pi hA hb ha =>
      rw [subst0_subst, subst0_subst]
      exact .beta_pi (hA.subst hσ) (hb.subst (substOk_lift hσ _)) (ha.subst hσ)
    | .beta_fst hA hB ha hb =>
      exact .beta_fst (hA.subst hσ) (hB.subst (substOk_lift hσ _)) (ha.subst hσ)
        (by have htmp := hb.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_snd hA hB ha hb =>
      rw [subst0_subst]
      exact .beta_snd (hA.subst hσ) (hB.subst (substOk_lift hσ _)) (ha.subst hσ)
        (by have htmp := hb.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_proj1 ha => exact .beta_proj1 (ha.subst hσ)
    | .beta_prop_true hC ht hf =>
      rw [subst0_subst]
      exact .beta_prop_true (hC.subst (substOk_lift hσ .prop))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_prop_false hC ht hf =>
      rw [subst0_subst]
      exact .beta_prop_false (hC.subst (substOk_lift hσ .prop))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_unit hC hu =>
      rw [subst0_subst]
      exact .beta_unit (hC.subst (substOk_lift hσ .unit))
        (by have htmp := hu.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_bool_true hC ht hf =>
      rw [subst0_subst]
      exact .beta_bool_true (hC.subst (substOk_lift hσ .bool))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_bool_false hC ht hf =>
      rw [subst0_subst]
      exact .beta_bool_false (hC.subst (substOk_lift hσ .bool))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .beta_nat_zero hC hz hs =>
      rw [subst0_subst]
      exact .beta_nat_zero (hC.subst (substOk_lift hσ .nat))
        (by have htmp := hz.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hs.subst hσ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [subst_natStepTarget] at htmp; exact htmp)
    | .beta_nat_succ hC hz hs hn =>
      rw [subst0_subst]
      exact .beta_nat_succ (hC.subst (substOk_lift hσ .nat))
        (by have htmp := hz.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hs.subst hσ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [subst_natStepTarget] at htmp; exact htmp)
        (hn.subst hσ)
    | .beta_eq hA hP ha hu =>
      rw [subst0_subst]
      exact .beta_eq (hA.subst hσ) (hP.subst (substOk_lift hσ _)) (ha.subst hσ)
        (by have htmp := hu.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .pi_eta (f := f) hA hf =>
      have hshift : CicL.subst (liftSub σ) (shift f) = shift (CicL.subst σ f) := by
        dsimp only [shift]; rw [subst_ren, ren_subst]
        exact subst_ext (fun _ => rfl) f
      dsimp only [CicL.subst, liftSub]; rw [hshift]; exact Conv.pi_eta (hA.subst hσ) (hf.subst hσ)
    | .sigma_eta hp => exact .sigma_eta (hp.subst hσ)
    | .rec1_eta hr => exact .rec1_eta (hr.subst hσ)
    | .prf_irrel hp hu hv => exact .prf_irrel (hp.subst hσ) (hu.subst hσ) (hv.subst hσ)
    | .empty_irrel hu hv => exact .empty_irrel (hu.subst hσ) (hv.subst hσ)
    | .cong_pi hA hB => exact .cong_pi (hA.subst hσ) (hB.subst (substOk_lift hσ _))
    | .cong_lam hA hb => exact .cong_lam (hA.subst hσ) (hb.subst (substOk_lift hσ _))
    | .cong_app hf ha =>
      rw [subst0_subst]
      exact .cong_app (hf.subst hσ) (ha.subst hσ)
    | .cong_sigma hA hB => exact .cong_sigma (hA.subst hσ) (hB.subst (substOk_lift hσ _))
    | .cong_pair hA hB ha hb =>
      exact .cong_pair (hA.subst hσ) (hB.subst (substOk_lift hσ _)) (ha.subst hσ)
        (by have htmp := hb.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .cong_fst hp => exact .cong_fst (hp.subst hσ)
    | .cong_snd hp =>
      rw [subst0_subst]
      exact .cong_snd (hp.subst hσ)
    | .cong_rec1 hA => exact .cong_rec1 (hA.subst hσ)
    | .cong_mkRec1 ha => exact .cong_mkRec1 (ha.subst hσ)
    | .cong_proj1 hr => exact .cong_proj1 (hr.subst hσ)
    | .cong_prf hp => exact .cong_prf (hp.subst hσ)
    | .cong_prfFalseElim hC hh => exact .cong_prfFalseElim (hC.subst hσ) (hh.subst hσ)
    | .cong_propRec hC ht hf hp =>
      rw [subst0_subst]
      exact .cong_propRec (hC.subst (substOk_lift hσ .prop))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (hp.subst hσ)
    | .cong_emptyRec hC he => exact .cong_emptyRec (hC.subst hσ) (he.subst hσ)
    | .cong_unitRec hC hu hx =>
      rw [subst0_subst]
      exact .cong_unitRec (hC.subst (substOk_lift hσ .unit))
        (by have htmp := hu.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (hx.subst hσ)
    | .cong_boolRec hC ht hf hb =>
      rw [subst0_subst]
      exact .cong_boolRec (hC.subst (substOk_lift hσ .bool))
        (by have htmp := ht.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hf.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (hb.subst hσ)
    | .cong_nsucc hn => exact .cong_nsucc (hn.subst hσ)
    | .cong_natRec hC hz hs hn =>
      rw [subst0_subst]
      exact .cong_natRec (hC.subst (substOk_lift hσ .nat))
        (by have htmp := hz.subst hσ; rw [subst0_subst] at htmp; exact htmp)
        (by have htmp := hs.subst hσ; dsimp only [CicL.ren, CicL.subst] at htmp; rw [subst_natStepTarget] at htmp; exact htmp)
        (hn.subst hσ)
    | .cong_eq hA ha hb => exact .cong_eq (hA.subst hσ) (ha.subst hσ) (hb.subst hσ)
    | .cong_refl hA ha => exact .cong_refl (hA.subst hσ) (ha.subst hσ)
    | .cong_eqRec hA hP ha hb hq hu =>
      rw [subst0_subst]
      exact .cong_eqRec (hA.subst hσ) (hP.subst (substOk_lift hσ _))
        (ha.subst hσ) (hb.subst hσ) (hq.subst hσ)
        (by have htmp := hu.subst hσ; rw [subst0_subst] at htmp; exact htmp)
    | .cong_uip hSet hA ha hb hp hq =>
      exact .cong_uip hSet.subst (hA.subst hσ) (ha.subst hσ) (hb.subst hσ) (hp.subst hσ) (hq.subst hσ)
end

theorem HasType.subst0 {Γ a A t B} (ht : HasType (A :: Γ) t B) (ha : HasType Γ a A) :
    HasType Γ (CicL.subst0 a t) (CicL.subst0 a B) :=
  ht.subst (substOk_sub0 ha)

theorem Conv.subst0 {Γ a A t u B} (h : Conv (A :: Γ) t u B) (ha : HasType Γ a A) :
    Conv Γ (CicL.subst0 a t) (CicL.subst0 a u) (CicL.subst0 a B) :=
  h.subst (substOk_sub0 ha)

end CicL
end CicCubical
