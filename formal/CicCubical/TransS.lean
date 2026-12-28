import CicCubical.IterSet

/-!
# Stratum S Calculi (`CicS`, `CcttS`) and Forward Translation (`TransS`) — Theorem 2

Formalizes:
1. **`CicS`**: De Bruijn Calculus of Inductive Constructions extended with Stratum S:
   - Universe hierarchy `type u : type (u + 1)`
   - Impredicative proof-irrelevant `prop : type 0` (`pTrue`, `pFalse`, `pForall`,
     `prf`, `prfTrue`, `prfFalseElim`), plus `propext`
   - Empty proposition `empty` (`False`) with large elimination and proof irrelevance
   - Two distinct empty `Type 0` inductive types `empty1`, `empty2` (used in Theorem 3a)
   - Algebraic types `unit`, `bool`, `nat`, dependent `pi`, `sigma`, `rec1`
   - `Prop`-valued equality `eq A a b : prop` with `refl`, `eqRec`
   - Quotients `quot A R`, `quotMk`, `quotLift`, `quotSound`
   - Accessibility `acc A R a : prop`, `accIntro`, `accRec`
   - `nonempty A : prop`, `nonemptyIntro`, and `choice` (`Classical.choice`)
   - Separation between definitional conversion `DefConvS` and path-cast conversion
     `PathConvS` (pinpointing `beta_eq_s`, `beta_quot`, `beta_acc`).

2. **`CcttS`**: Target Cartesian Cubical Type Theory with `Ω`, `El` (judgmental
   proof irrelevance **proved** from `rec1_eta + pi_eta + empty_eta`), coded
   iterative-set universe `U u` / `ElU` / `V u` / `vSet` / `uExt` / `coeU`,
   `lem`-powered `squash`, propositional truncation `trunc`, global choice `eps`,
   0-truncated HIT quotients (`uQuot`, `qMk`, `qLift`, `qSound`, path-valued `qBetaPath`),
   and accessibility (`acc`, `accIn`, `accRec`, path-valued `accBetaPath`).

3. **`TransS` (Theorem 2)**:
   - `fwdS : CicS.Term → CcttS.Term`
   - `fwdS_sound` & `fwdS_defConv_sound`: forward typing & definitional-conversion soundness
   - `fwdS_pathConv_sound`: path-obligation soundness for `Eq.rec`, `Quot.lift`, `Acc.rec`,
     `Quot.sound`, `propext`
   - `fwdS_cast_sound`: cast-inserted soundness along `PathConvS` traces via `coeU`.
-/

namespace CicCubical

/-! ## Part 1: Source Stratum S Calculus (`CicS`) -/

namespace CicS

inductive Term : Type
  | var (x : Nat)
  | type (u : Nat)
  -- Impredicative Prop & propositional extensionality
  | prop
  | pTrue
  | pFalse
  | pForall (A P : Term)
  | prf (p : Term)
  | prfTrue
  | prfFalseElim (C h : Term)
  | pForallLam (A b : Term)
  | pForallApp (A P f a : Term)
  | propext (P Q hPQ hQP : Term)
  -- Empty proposition (False) and two distinct Type-0 empty inductives
  | empty
  | emptyRec (C e : Term)
  | empty1
  | empty1Rec (C e : Term)
  | empty2
  | empty2Rec (C e : Term)
  -- Base algebraic types
  | unit
  | unitTT
  | bool
  | btrue
  | bfalse
  | boolRec (C t f b : Term)
  | nat
  | nzero
  | nsucc (n : Term)
  | natRec (C z s n : Term)
  -- Dependent products, pairs, 1-field eta records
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
  -- Prop-valued equality
  | eq (A a b : Term)
  | refl (A a : Term)
  | eqRec (A P a b q u : Term)
  -- Quotients
  | quot (A R : Term)
  | quotMk (A R a : Term)
  | quotLift (A R B f resp q : Term)
  | quotSound (A R a b h : Term)
  -- Accessibility (Acc)
  | acc (A R a : Term)
  | accIntro (A R a f : Term)
  | accRec (A R P a h step : Term)
  -- Nonempty & Classical.choice
  | nonempty (A : Term)
  | nonemptyIntro (A a : Term)
  | choice (A h : Term)
  deriving DecidableEq, Repr

abbrev Ctx := List Term

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : Term → Term
  | .var x => .var (ρ x)
  | .type u => .type u
  | .prop => .prop
  | .pTrue => .pTrue
  | .pFalse => .pFalse
  | .pForall A P => .pForall (ren ρ A) (ren (liftRen ρ) P)
  | .prf p => .prf (ren ρ p)
  | .prfTrue => .prfTrue
  | .prfFalseElim C h => .prfFalseElim (ren ρ C) (ren ρ h)
  | .pForallLam A b => .pForallLam (ren ρ A) (ren (liftRen ρ) b)
  | .pForallApp A P f a => .pForallApp (ren ρ A) (ren (liftRen ρ) P) (ren ρ f) (ren ρ a)
  | .propext P Q hPQ hQP => .propext (ren ρ P) (ren ρ Q) (ren ρ hPQ) (ren ρ hQP)
  | .empty => .empty
  | .emptyRec C e => .emptyRec (ren ρ C) (ren ρ e)
  | .empty1 => .empty1
  | .empty1Rec C e => .empty1Rec (ren ρ C) (ren ρ e)
  | .empty2 => .empty2
  | .empty2Rec C e => .empty2Rec (ren ρ C) (ren ρ e)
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
  | .eq A a b => .eq (ren ρ A) (ren ρ a) (ren ρ b)
  | .refl A a => .refl (ren ρ A) (ren ρ a)
  | .eqRec A P a b q u =>
      .eqRec (ren ρ A) (ren (liftRen ρ) P) (ren ρ a) (ren ρ b) (ren ρ q) (ren ρ u)
  | .quot A R => .quot (ren ρ A) (ren ρ R)
  | .quotMk A R a => .quotMk (ren ρ A) (ren ρ R) (ren ρ a)
  | .quotLift A R B f resp q =>
      .quotLift (ren ρ A) (ren ρ R) (ren ρ B) (ren ρ f) (ren ρ resp) (ren ρ q)
  | .quotSound A R a b h => .quotSound (ren ρ A) (ren ρ R) (ren ρ a) (ren ρ b) (ren ρ h)
  | .acc A R a => .acc (ren ρ A) (ren ρ R) (ren ρ a)
  | .accIntro A R a f => .accIntro (ren ρ A) (ren ρ R) (ren ρ a) (ren ρ f)
  | .accRec A R P a h step =>
      .accRec (ren ρ A) (ren ρ R) (ren (liftRen ρ) P) (ren ρ a) (ren ρ h) (ren ρ step)
  | .nonempty A => .nonempty (ren ρ A)
  | .nonemptyIntro A a => .nonemptyIntro (ren ρ A) (ren ρ a)
  | .choice A h => .choice (ren ρ A) (ren ρ h)

def shift (t : Term) : Term := ren (· + 1) t

def liftSub (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift (σ n)

def subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .type u => .type u
  | .prop => .prop
  | .pTrue => .pTrue
  | .pFalse => .pFalse
  | .pForall A P => .pForall (subst σ A) (subst (liftSub σ) P)
  | .prf p => .prf (subst σ p)
  | .prfTrue => .prfTrue
  | .prfFalseElim C h => .prfFalseElim (subst σ C) (subst σ h)
  | .pForallLam A b => .pForallLam (subst σ A) (subst (liftSub σ) b)
  | .pForallApp A P f a => .pForallApp (subst σ A) (subst (liftSub σ) P) (subst σ f) (subst σ a)
  | .propext P Q hPQ hQP => .propext (subst σ P) (subst σ Q) (subst σ hPQ) (subst σ hQP)
  | .empty => .empty
  | .emptyRec C e => .emptyRec (subst σ C) (subst σ e)
  | .empty1 => .empty1
  | .empty1Rec C e => .empty1Rec (subst σ C) (subst σ e)
  | .empty2 => .empty2
  | .empty2Rec C e => .empty2Rec (subst σ C) (subst σ e)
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
  | .eq A a b => .eq (subst σ A) (subst σ a) (subst σ b)
  | .refl A a => .refl (subst σ A) (subst σ a)
  | .eqRec A P a b q u =>
      .eqRec (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ b) (subst σ q) (subst σ u)
  | .quot A R => .quot (subst σ A) (subst σ R)
  | .quotMk A R a => .quotMk (subst σ A) (subst σ R) (subst σ a)
  | .quotLift A R B f resp q =>
      .quotLift (subst σ A) (subst σ R) (subst σ B) (subst σ f) (subst σ resp) (subst σ q)
  | .quotSound A R a b h => .quotSound (subst σ A) (subst σ R) (subst σ a) (subst σ b) (subst σ h)
  | .acc A R a => .acc (subst σ A) (subst σ R) (subst σ a)
  | .accIntro A R a f => .accIntro (subst σ A) (subst σ R) (subst σ a) (subst σ f)
  | .accRec A R P a h step =>
      .accRec (subst σ A) (subst σ R) (subst (liftSub σ) P) (subst σ a) (subst σ h) (subst σ step)
  | .nonempty A => .nonempty (subst σ A)
  | .nonemptyIntro A a => .nonemptyIntro (subst σ A) (subst σ a)
  | .choice A h => .choice (subst σ A) (subst σ h)

def sub0 (a : Term) : Nat → Term
  | 0 => a
  | n + 1 => .var n

def subst0 (a b : Term) : Term := subst (sub0 a) b

def natStepSub : Nat → Term
  | 0 => .nsucc (.var 1)
  | n + 1 => .var (n + 2)

def natStepTarget (C : Term) : Term := subst natStepSub C

def arrow (A B : Term) : Term := .pi A (shift B)
def relTy (A : Term) : Term := arrow A (arrow A .prop)

def quotRespTy (A R B f : Term) : Term :=
  .pi A (.pi (shift A)
    (.pi (.prf (.app (.app (shift (shift R)) (.var 1)) (.var 0)))
      (.prf (.eq (shift (shift (shift B)))
        (.app (shift (shift (shift f))) (.var 2))
        (.app (shift (shift (shift f))) (.var 1))))))

def accIntroArgTy (A R a : Term) : Term :=
  .pi A (.pi (.prf (.app (.app (shift R) (.var 0)) (shift a)))
    (.prf (.acc (shift (shift A)) (shift (shift R)) (.var 1))))

def accStepTy (A R P : Term) : Term :=
  .pi A
    (.pi (accIntroArgTy (shift A) (shift R) (.var 0))
      (.pi (.pi (shift (shift A))
              (.pi (.prf (.app (.app (shift (shift (shift R))) (.var 0)) (.var 2)))
                (ren (fun | 0 => 1 | n + 1 => n + 4) P)))
        (ren (fun | 0 => 2 | n + 1 => n + 3) P)))

def accRecCall (A R P a f step : Term) : Term :=
  .lam A (.lam (.prf (.app (.app (shift R) (.var 0)) (shift a)))
    (.accRec (shift (shift A)) (shift (shift R)) (ren (liftRen (fun n => n + 2)) P)
      (.var 1) (.app (.app (shift (shift f)) (.var 1)) (.var 0)) (shift (shift step))))

def lookup : Ctx → Nat → Option Term
  | [], _ => none
  | A :: _, 0 => some (shift A)
  | _ :: Γ, n + 1 => (lookup Γ n).map shift

/-! ### Typing (`HasTypeS`), Definitional Conversion (`DefConvS`), and Path Conversion (`PathConvS`) -/

mutual
  inductive HasTypeS : Ctx → Term → Term → Prop
    | var {Γ x A} :
        lookup Γ x = some A →
        HasTypeS Γ (.var x) A
    | type {Γ u} :
        HasTypeS Γ (.type u) (.type (u + 1))
    | prop {Γ} :
        HasTypeS Γ .prop (.type 0)
    | pTrue {Γ} :
        HasTypeS Γ .pTrue .prop
    | pFalse {Γ} :
        HasTypeS Γ .pFalse .prop
    | pForall {Γ A P u} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) P .prop →
        HasTypeS Γ (.pForall A P) .prop
    | prf {Γ p} :
        HasTypeS Γ p .prop →
        HasTypeS Γ (.prf p) (.type 0)
    | prfTrue {Γ} :
        HasTypeS Γ .prfTrue (.prf .pTrue)
    | prfFalseElim {Γ C h u} :
        HasTypeS Γ C (.type u) →
        HasTypeS Γ h (.prf .pFalse) →
        HasTypeS Γ (.prfFalseElim C h) C
    | pForallLam {Γ A b P u} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) P .prop →
        HasTypeS (A :: Γ) b (.prf P) →
        HasTypeS Γ (.pForallLam A b) (.prf (.pForall A P))
    | pForallApp {Γ A P f a u} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) P .prop →
        HasTypeS Γ f (.prf (.pForall A P)) →
        HasTypeS Γ a A →
        HasTypeS Γ (.pForallApp A P f a) (.prf (subst0 a P))
    | propext {Γ P Q hPQ hQP} :
        HasTypeS Γ P .prop →
        HasTypeS Γ Q .prop →
        HasTypeS Γ hPQ (arrow (.prf P) (.prf Q)) →
        HasTypeS Γ hQP (arrow (.prf Q) (.prf P)) →
        HasTypeS Γ (.propext P Q hPQ hQP) (.prf (.eq .prop P Q))
    | empty {Γ} :
        HasTypeS Γ .empty (.type 0)
    | emptyRec {Γ C e u} :
        HasTypeS Γ C (.type u) →
        HasTypeS Γ e .empty →
        HasTypeS Γ (.emptyRec C e) C
    | empty1 {Γ} :
        HasTypeS Γ .empty1 (.type 0)
    | empty1Rec {Γ C e u} :
        HasTypeS Γ C (.type u) →
        HasTypeS Γ e .empty1 →
        HasTypeS Γ (.empty1Rec C e) C
    | empty2 {Γ} :
        HasTypeS Γ .empty2 (.type 0)
    | empty2Rec {Γ C e u} :
        HasTypeS Γ C (.type u) →
        HasTypeS Γ e .empty2 →
        HasTypeS Γ (.empty2Rec C e) C
    | unit {Γ} :
        HasTypeS Γ .unit (.type 0)
    | unitTT {Γ} :
        HasTypeS Γ .unitTT .unit
    | bool {Γ} :
        HasTypeS Γ .bool (.type 0)
    | btrue {Γ} :
        HasTypeS Γ .btrue .bool
    | bfalse {Γ} :
        HasTypeS Γ .bfalse .bool
    | boolRec {Γ C t f b v} :
        HasTypeS (.bool :: Γ) C (.type v) →
        HasTypeS Γ t (subst0 .btrue C) →
        HasTypeS Γ f (subst0 .bfalse C) →
        HasTypeS Γ b .bool →
        HasTypeS Γ (.boolRec C t f b) (subst0 b C)
    | nat {Γ} :
        HasTypeS Γ .nat (.type 0)
    | nzero {Γ} :
        HasTypeS Γ .nzero .nat
    | nsucc {Γ n} :
        HasTypeS Γ n .nat →
        HasTypeS Γ (.nsucc n) .nat
    | natRec {Γ C z s n v} :
        HasTypeS (.nat :: Γ) C (.type v) →
        HasTypeS Γ z (subst0 .nzero C) →
        HasTypeS Γ s (.pi .nat (.pi C (natStepTarget C))) →
        HasTypeS Γ n .nat →
        HasTypeS Γ (.natRec C z s n) (subst0 n C)
    | pi {Γ A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ (.pi A B) (.type (max u v))
    | lam {Γ A b B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS (A :: Γ) b B →
        HasTypeS Γ (.lam A b) (.pi A B)
    | app {Γ f a A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ f (.pi A B) →
        HasTypeS Γ a A →
        HasTypeS Γ (.app f a) (subst0 a B)
    | sigma {Γ A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ (.sigma A B) (.type (max u v))
    | pair {Γ A B a b u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ a A →
        HasTypeS Γ b (subst0 a B) →
        HasTypeS Γ (.pair a b) (.sigma A B)
    | fst {Γ p A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ p (.sigma A B) →
        HasTypeS Γ (.fst p) A
    | snd {Γ p A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ p (.sigma A B) →
        HasTypeS Γ (.snd p) (subst0 (.fst p) B)
    | rec1 {Γ A u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ (.rec1 A) (.type u)
    | mkRec1 {Γ a A u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ a A →
        HasTypeS Γ (.mkRec1 a) (.rec1 A)
    | proj1 {Γ r A u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ r (.rec1 A) →
        HasTypeS Γ (.proj1 r) A
    | eq {Γ A a b u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ a A →
        HasTypeS Γ b A →
        HasTypeS Γ (.eq A a b) .prop
    | refl {Γ A a u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ a A →
        HasTypeS Γ (.refl A a) (.prf (.eq A a a))
    | eqRec {Γ A P a b q uTerm u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) P (.type v) →
        HasTypeS Γ a A →
        HasTypeS Γ b A →
        HasTypeS Γ q (.prf (.eq A a b)) →
        HasTypeS Γ uTerm (subst0 a P) →
        HasTypeS Γ (.eqRec A P a b q uTerm) (subst0 b P)
    | quot {Γ A R u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS Γ (.quot A R) (.type u)
    | quotMk {Γ A R a u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS Γ a A →
        HasTypeS Γ (.quotMk A R a) (.quot A R)
    | quotLift {Γ A R B f resp q u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS Γ B (.type v) →
        HasTypeS Γ f (arrow A B) →
        HasTypeS Γ resp (quotRespTy A R B f) →
        HasTypeS Γ q (.quot A R) →
        HasTypeS Γ (.quotLift A R B f resp q) B
    | quotSound {Γ A R a b h u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS Γ a A →
        HasTypeS Γ b A →
        HasTypeS Γ h (.prf (.app (.app R a) b)) →
        HasTypeS Γ (.quotSound A R a b h) (.prf (.eq (.quot A R) (.quotMk A R a) (.quotMk A R b)))
    | acc {Γ A R a u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS Γ a A →
        HasTypeS Γ (.acc A R a) .prop
    | accIntro {Γ A R a f u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS Γ a A →
        HasTypeS Γ f (accIntroArgTy A R a) →
        HasTypeS Γ (.accIntro A R a f) (.prf (.acc A R a))
    | accRec {Γ A R P a h step u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ R (relTy A) →
        HasTypeS (A :: Γ) P (.type v) →
        HasTypeS Γ a A →
        HasTypeS Γ h (.prf (.acc A R a)) →
        HasTypeS Γ step (accStepTy A R P) →
        HasTypeS Γ (.accRec A R P a h step) (subst0 a P)
    | nonempty {Γ A u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ (.nonempty A) .prop
    | nonemptyIntro {Γ A a u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ a A →
        HasTypeS Γ (.nonemptyIntro A a) (.prf (.nonempty A))
    | choice {Γ A h u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ h (.prf (.nonempty A)) →
        HasTypeS Γ (.choice A h) A
    | conv {Γ t A B u} :
        HasTypeS Γ t A →
        DefConvS Γ A B (.type u) →
        HasTypeS Γ t B

  inductive DefConvS : Ctx → Term → Term → Term → Prop
    | refl {Γ t A} :
        HasTypeS Γ t A →
        DefConvS Γ t t A
    | symm {Γ t u A} :
        DefConvS Γ t u A →
        DefConvS Γ u t A
    | trans {Γ t u v A} :
        DefConvS Γ t u A →
        DefConvS Γ u v A →
        DefConvS Γ t v A
    | conv_ty {Γ t u A B k} :
        DefConvS Γ t u A →
        DefConvS Γ A B (.type k) →
        DefConvS Γ t u B
    | beta_pi {Γ A b B a u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS (A :: Γ) b B →
        HasTypeS Γ a A →
        DefConvS Γ (.app (.lam A b) a) (subst0 a b) (subst0 a B)
    | beta_fst {Γ A B a b u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ a A →
        HasTypeS Γ b (subst0 a B) →
        DefConvS Γ (.fst (.pair a b)) a A
    | beta_snd {Γ A B a b u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ a A →
        HasTypeS Γ b (subst0 a B) →
        DefConvS Γ (.snd (.pair a b)) b (subst0 a B)
    | beta_proj1 {Γ a A u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ a A →
        DefConvS Γ (.proj1 (.mkRec1 a)) a A
    | beta_bool_true {Γ C t f v} :
        HasTypeS (.bool :: Γ) C (.type v) →
        HasTypeS Γ t (subst0 .btrue C) →
        HasTypeS Γ f (subst0 .bfalse C) →
        DefConvS Γ (.boolRec C t f .btrue) t (subst0 .btrue C)
    | beta_bool_false {Γ C t f v} :
        HasTypeS (.bool :: Γ) C (.type v) →
        HasTypeS Γ t (subst0 .btrue C) →
        HasTypeS Γ f (subst0 .bfalse C) →
        DefConvS Γ (.boolRec C t f .bfalse) f (subst0 .bfalse C)
    | beta_nat_zero {Γ C z s v} :
        HasTypeS (.nat :: Γ) C (.type v) →
        HasTypeS Γ z (subst0 .nzero C) →
        HasTypeS Γ s (.pi .nat (.pi C (natStepTarget C))) →
        DefConvS Γ (.natRec C z s .nzero) z (subst0 .nzero C)
    | beta_nat_succ {Γ C z s n v} :
        HasTypeS (.nat :: Γ) C (.type v) →
        HasTypeS Γ z (subst0 .nzero C) →
        HasTypeS Γ s (.pi .nat (.pi C (natStepTarget C))) →
        HasTypeS Γ n .nat →
        DefConvS Γ (.natRec C z s (.nsucc n)) (.app (.app s n) (.natRec C z s n)) (subst0 (.nsucc n) C)
    | pi_eta {Γ f A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ f (.pi A B) →
        DefConvS Γ f (.lam A (.app (shift f) (.var 0))) (.pi A B)
    | sigma_eta {Γ p A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        HasTypeS Γ p (.sigma A B) →
        DefConvS Γ p (.pair (.fst p) (.snd p)) (.sigma A B)
    | rec1_eta {Γ r A u} :
        HasTypeS Γ A (.type u) →
        HasTypeS Γ r (.rec1 A) →
        DefConvS Γ r (.mkRec1 (.proj1 r)) (.rec1 A)
    | prf_irrel {Γ p u v} :
        HasTypeS Γ p .prop →
        HasTypeS Γ u (.prf p) →
        HasTypeS Γ v (.prf p) →
        DefConvS Γ u v (.prf p)
    | empty_irrel {Γ u v} :
        HasTypeS Γ u .empty →
        HasTypeS Γ v .empty →
        DefConvS Γ u v .empty
    | cong_pi {Γ A A' B B' u v} :
        DefConvS Γ A A' (.type u) →
        DefConvS (A :: Γ) B B' (.type v) →
        DefConvS Γ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_sigma {Γ A A' B B' u v} :
        DefConvS Γ A A' (.type u) →
        DefConvS (A :: Γ) B B' (.type v) →
        DefConvS Γ (.sigma A B) (.sigma A' B') (.type (max u v))
    | cong_rec1 {Γ A A' u} :
        DefConvS Γ A A' (.type u) →
        DefConvS Γ (.rec1 A) (.rec1 A') (.type u)
    | cong_prf {Γ p p'} :
        DefConvS Γ p p' .prop →
        DefConvS Γ (.prf p) (.prf p') (.type 0)
    | cong_app {Γ f f' a a' A B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        DefConvS Γ f f' (.pi A B) →
        DefConvS Γ a a' A →
        DefConvS Γ (.app f a) (.app f' a') (subst0 a B)
    | cong_lam {Γ A b b' B u v} :
        HasTypeS Γ A (.type u) →
        HasTypeS (A :: Γ) B (.type v) →
        DefConvS (A :: Γ) b b' B →
        DefConvS Γ (.lam A b) (.lam A b') (.pi A B)
    | cong_mkRec1 {Γ a a' A u} :
        HasTypeS Γ A (.type u) →
        DefConvS Γ a a' A →
        DefConvS Γ (.mkRec1 a) (.mkRec1 a') (.rec1 A)
end

/-- Full Stratum S conversion trace (`PathConvS`), extending `DefConvS` with the
    non-definitional Stratum S reductions (`beta_eq_s`, `beta_quot`, `beta_acc`)
    and propositional extensionality / quotient soundness. -/
inductive PathConvS : Ctx → Term → Term → Term → Prop
  | ofDef {Γ t u A k} :
      HasTypeS Γ A (.type k) →
      HasTypeS Γ t A →
      DefConvS Γ t u A →
      PathConvS Γ t u A
  | symm {Γ t u A k} :
      HasTypeS Γ A (.type k) →
      HasTypeS Γ t A →
      HasTypeS Γ u A →
      PathConvS Γ t u A →
      PathConvS Γ u t A
  | trans {Γ t u v A k} :
      HasTypeS Γ A (.type k) →
      HasTypeS Γ t A →
      HasTypeS Γ u A →
      HasTypeS Γ v A →
      PathConvS Γ t u A →
      PathConvS Γ u v A →
      PathConvS Γ t v A
  | beta_eq_s {Γ A P a uTerm u v} :
      HasTypeS Γ A (.type u) →
      HasTypeS (A :: Γ) P (.type v) →
      HasTypeS Γ a A →
      HasTypeS Γ uTerm (subst0 a P) →
      PathConvS Γ (.eqRec A P a a (.refl A a) uTerm) uTerm (subst0 a P)
  | beta_quot {Γ A R B f resp a u v} :
      HasTypeS Γ A (.type u) →
      HasTypeS Γ R (relTy A) →
      HasTypeS Γ B (.type v) →
      HasTypeS Γ f (arrow A B) →
      HasTypeS Γ resp (quotRespTy A R B f) →
      HasTypeS Γ a A →
      PathConvS Γ (.quotLift A R B f resp (.quotMk A R a)) (.app f a) B
  | beta_acc {Γ A R P a f step u v} :
      HasTypeS Γ A (.type u) →
      HasTypeS Γ R (relTy A) →
      HasTypeS (A :: Γ) P (.type v) →
      HasTypeS Γ a A →
      HasTypeS Γ f (accIntroArgTy A R a) →
      HasTypeS Γ step (accStepTy A R P) →
      PathConvS Γ
        (.accRec A R P a (.accIntro A R a f) step)
        (.app (.app (.app step a) f) (accRecCall A R P a f step))
        (subst0 a P)
  | quot_sound {Γ A R a b h u} :
      HasTypeS Γ A (.type u) →
      HasTypeS Γ R (relTy A) →
      HasTypeS Γ a A →
      HasTypeS Γ b A →
      HasTypeS Γ h (.prf (.app (.app R a) b)) →
      PathConvS Γ (.quotMk A R a) (.quotMk A R b) (.quot A R)
  | prop_ext {Γ P Q hPQ hQP} :
      HasTypeS Γ P .prop →
      HasTypeS Γ Q .prop →
      HasTypeS Γ hPQ (arrow (.prf P) (.prf Q)) →
      HasTypeS Γ hQP (arrow (.prf Q) (.prf P)) →
      PathConvS Γ P Q .prop

/-- Extended typing with explicit path-cast obligations (`HasTypeCastS`):
    allows casting along any `PathConvS Γ A B (.type u)` trace. -/
inductive HasTypeCastS : Ctx → Term → Term → Prop
  | ofBase {Γ t A} :
      HasTypeS Γ t A →
      HasTypeCastS Γ t A
  | castConv {Γ t A B u} :
      HasTypeCastS Γ t A →
      HasTypeS Γ A (.type u) →
      HasTypeS Γ B (.type u) →
      PathConvS Γ A B (.type u) →
      HasTypeCastS Γ t B

end CicS

/-! ## Part 2: Target Stratum S Calculus (`CcttS`) -/

namespace CcttS

inductive Term : Type
  | var (x : Nat)
  | type (u : Nat)
  -- Coded iterative-set universe `U`, carrier `ElU`, iterative sets `V`, `vSet`
  | U (u : Nat)
  | ElU (A : Term)
  | V (u : Nat)
  | vEmpty (u : Nat)
  | vSet (A : Term)
  | uExt (A B p : Term)
  | coeU (A B p t : Term)
  -- Coded type formers in `U`
  | uType (u : Nat)
  | uOmega
  | uEl (p : Term)
  | uEmpty
  | uEmpty1
  | uEmpty1Rec (C e : Term)
  | uEmpty2
  | uEmpty2Rec (C e : Term)
  | uUnit
  | uBool
  | uNat
  | uPi (A B : Term)
  | uSigma (A B : Term)
  | uRec1 (A : Term)
  | uQuot (A R : Term)
  -- Strict proposition classifier `Ω` (`El p` defined below, NOT primitive!)
  | omega
  | otrue
  | ofalse
  | omegaRec (C t f p : Term)
  | squash (A : Term)
  | squashIn (a : Term)
  | squashOut (A h : Term)
  | boolExt (p q hpq hqp : Term)
  -- Propositional truncation `∥ A ∥₁`, hSet witness for coded types, and global choice `eps`
  | uIsSet (A : Term)
  | trunc (A : Term)
  | truncIn (a : Term)
  | truncIsProp (A : Term)
  | eps (A h : Term)
  -- Base types & dependent type formers
  | empty
  | emptyRec (C e : Term)
  | unit
  | unitTT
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
  -- Cubical paths & transport
  | path (A a b : Term)
  | refl (A a : Term)
  | pathSym (A a b p : Term)
  | pathTrans (A a b c p q : Term)
  | transport (A P a b q u : Term)
  | transportBetaPath (A P a u : Term)
  -- 0-truncated HIT quotients (path-valued β!)
  | qMk (A R a : Term)
  | qLift (A R B f resp q : Term)
  | qSound (A R a b h : Term)
  | qBetaPath (A R B f resp a : Term)
  -- Accessibility (path-valued β!)
  | acc (A R a : Term)
  | accIn (A R a f : Term)
  | accRec (A R P a h step : Term)
  | accBetaPath (A R P a f step : Term)
  deriving DecidableEq, Repr

abbrev Ctx := List Term

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : Term → Term
  | .var x => .var (ρ x)
  | .type u => .type u
  | .U u => .U u
  | .ElU A => .ElU (ren ρ A)
  | .V u => .V u
  | .vEmpty u => .vEmpty u
  | .vSet A => .vSet (ren ρ A)
  | .uExt A B p => .uExt (ren ρ A) (ren ρ B) (ren ρ p)
  | .coeU A B p t => .coeU (ren ρ A) (ren ρ B) (ren ρ p) (ren ρ t)
  | .uType u => .uType u
  | .uOmega => .uOmega
  | .uEl p => .uEl (ren ρ p)
  | .uEmpty => .uEmpty
  | .uEmpty1 => .uEmpty1
  | .uEmpty1Rec C e => .uEmpty1Rec (ren ρ C) (ren ρ e)
  | .uEmpty2 => .uEmpty2
  | .uEmpty2Rec C e => .uEmpty2Rec (ren ρ C) (ren ρ e)
  | .uUnit => .uUnit
  | .uBool => .uBool
  | .uNat => .uNat
  | .uPi A B => .uPi (ren ρ A) (ren (liftRen ρ) B)
  | .uSigma A B => .uSigma (ren ρ A) (ren (liftRen ρ) B)
  | .uRec1 A => .uRec1 (ren ρ A)
  | .uQuot A R => .uQuot (ren ρ A) (ren ρ R)
  | .omega => .omega
  | .otrue => .otrue
  | .ofalse => .ofalse
  | .omegaRec C t f p => .omegaRec (ren (liftRen ρ) C) (ren ρ t) (ren ρ f) (ren ρ p)
  | .squash A => .squash (ren ρ A)
  | .squashIn a => .squashIn (ren ρ a)
  | .squashOut A h => .squashOut (ren ρ A) (ren ρ h)
  | .boolExt p q hpq hqp => .boolExt (ren ρ p) (ren ρ q) (ren ρ hpq) (ren ρ hqp)
  | .uIsSet A => .uIsSet (ren ρ A)
  | .trunc A => .trunc (ren ρ A)
  | .truncIn a => .truncIn (ren ρ a)
  | .truncIsProp A => .truncIsProp (ren ρ A)
  | .eps A h => .eps (ren ρ A) (ren ρ h)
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
  | .pathSym A a b p => .pathSym (ren ρ A) (ren ρ a) (ren ρ b) (ren ρ p)
  | .pathTrans A a b c p q => .pathTrans (ren ρ A) (ren ρ a) (ren ρ b) (ren ρ c) (ren ρ p) (ren ρ q)
  | .transport A P a b q u =>
      .transport (ren ρ A) (ren (liftRen ρ) P) (ren ρ a) (ren ρ b) (ren ρ q) (ren ρ u)
  | .transportBetaPath A P a u =>
      .transportBetaPath (ren ρ A) (ren (liftRen ρ) P) (ren ρ a) (ren ρ u)
  | .qMk A R a => .qMk (ren ρ A) (ren ρ R) (ren ρ a)
  | .qLift A R B f resp q =>
      .qLift (ren ρ A) (ren ρ R) (ren ρ B) (ren ρ f) (ren ρ resp) (ren ρ q)
  | .qSound A R a b h => .qSound (ren ρ A) (ren ρ R) (ren ρ a) (ren ρ b) (ren ρ h)
  | .qBetaPath A R B f resp a =>
      .qBetaPath (ren ρ A) (ren ρ R) (ren ρ B) (ren ρ f) (ren ρ resp) (ren ρ a)
  | .acc A R a => .acc (ren ρ A) (ren ρ R) (ren ρ a)
  | .accIn A R a f => .accIn (ren ρ A) (ren ρ R) (ren ρ a) (ren ρ f)
  | .accRec A R P a h step =>
      .accRec (ren ρ A) (ren ρ R) (ren (liftRen ρ) P) (ren ρ a) (ren ρ h) (ren ρ step)
  | .accBetaPath A R P a f step =>
      .accBetaPath (ren ρ A) (ren ρ R) (ren (liftRen ρ) P) (ren ρ a) (ren ρ f) (ren ρ step)

def shift (t : Term) : Term := ren (· + 1) t

def liftSub (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift (σ n)

def subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .type u => .type u
  | .U u => .U u
  | .ElU A => .ElU (subst σ A)
  | .V u => .V u
  | .vEmpty u => .vEmpty u
  | .vSet A => .vSet (subst σ A)
  | .uExt A B p => .uExt (subst σ A) (subst σ B) (subst σ p)
  | .coeU A B p t => .coeU (subst σ A) (subst σ B) (subst σ p) (subst σ t)
  | .uType u => .uType u
  | .uOmega => .uOmega
  | .uEl p => .uEl (subst σ p)
  | .uEmpty => .uEmpty
  | .uEmpty1 => .uEmpty1
  | .uEmpty1Rec C e => .uEmpty1Rec (subst σ C) (subst σ e)
  | .uEmpty2 => .uEmpty2
  | .uEmpty2Rec C e => .uEmpty2Rec (subst σ C) (subst σ e)
  | .uUnit => .uUnit
  | .uBool => .uBool
  | .uNat => .uNat
  | .uPi A B => .uPi (subst σ A) (subst (liftSub σ) B)
  | .uSigma A B => .uSigma (subst σ A) (subst (liftSub σ) B)
  | .uRec1 A => .uRec1 (subst σ A)
  | .uQuot A R => .uQuot (subst σ A) (subst σ R)
  | .omega => .omega
  | .otrue => .otrue
  | .ofalse => .ofalse
  | .omegaRec C t f p => .omegaRec (subst (liftSub σ) C) (subst σ t) (subst σ f) (subst σ p)
  | .squash A => .squash (subst σ A)
  | .squashIn a => .squashIn (subst σ a)
  | .squashOut A h => .squashOut (subst σ A) (subst σ h)
  | .boolExt p q hpq hqp => .boolExt (subst σ p) (subst σ q) (subst σ hpq) (subst σ hqp)
  | .uIsSet A => .uIsSet (subst σ A)
  | .trunc A => .trunc (subst σ A)
  | .truncIn a => .truncIn (subst σ a)
  | .truncIsProp A => .truncIsProp (subst σ A)
  | .eps A h => .eps (subst σ A) (subst σ h)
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
  | .pathSym A a b p => .pathSym (subst σ A) (subst σ a) (subst σ b) (subst σ p)
  | .pathTrans A a b c p q => .pathTrans (subst σ A) (subst σ a) (subst σ b) (subst σ c) (subst σ p) (subst σ q)
  | .transport A P a b q u =>
      .transport (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ b) (subst σ q) (subst σ u)
  | .transportBetaPath A P a u =>
      .transportBetaPath (subst σ A) (subst (liftSub σ) P) (subst σ a) (subst σ u)
  | .qMk A R a => .qMk (subst σ A) (subst σ R) (subst σ a)
  | .qLift A R B f resp q =>
      .qLift (subst σ A) (subst σ R) (subst σ B) (subst σ f) (subst σ resp) (subst σ q)
  | .qSound A R a b h => .qSound (subst σ A) (subst σ R) (subst σ a) (subst σ b) (subst σ h)
  | .qBetaPath A R B f resp a =>
      .qBetaPath (subst σ A) (subst σ R) (subst σ B) (subst σ f) (subst σ resp) (subst σ a)
  | .acc A R a => .acc (subst σ A) (subst σ R) (subst σ a)
  | .accIn A R a f => .accIn (subst σ A) (subst σ R) (subst σ a) (subst σ f)
  | .accRec A R P a h step =>
      .accRec (subst σ A) (subst σ R) (subst (liftSub σ) P) (subst σ a) (subst σ h) (subst σ step)
  | .accBetaPath A R P a f step =>
      .accBetaPath (subst σ A) (subst σ R) (subst (liftSub σ) P) (subst σ a) (subst σ f) (subst σ step)

def sub0 (a : Term) : Nat → Term
  | 0 => a
  | n + 1 => .var n

def subst0 (a b : Term) : Term := subst (sub0 a) b

def natStepSub : Nat → Term
  | 0 => .nsucc (.var 1)
  | n + 1 => .var (n + 2)

def natStepTarget (C : Term) : Term := subst natStepSub C

/-- Defined strict-prop decoding `El p := record { holds : (p ≡ false) → ⊥ }`. -/
def El (p : Term) : Term := .rec1 (.pi (.path .omega p .ofalse) .empty)

/-- Propositional contractibility (`IsProp A := Π (x y : A), Path A x y`). -/
def isProp (A : Term) : Term :=
  .pi A (.pi (shift A) (.path (shift (shift A)) (.var 1) (.var 0)))

/-- 0-truncation (`IsSet A := Π (x y : A), IsProp (Path A x y)`). -/
def isSet (A : Term) : Term :=
  .pi A (.pi (shift A) (isProp (.path (shift (shift A)) (.var 1) (.var 0))))

def arrow (A B : Term) : Term := .pi A (shift B)

/-- Coded relation type `ElU (uPi A (uPi (shift A) uOmega))`. -/
def uArrow (A B : Term) : Term := .uPi A (shift B)
def uRelTy (A : Term) : Term := uArrow A (uArrow A .uOmega)

def uQuotRespTy (A R B f : Term) : Term :=
  .uPi A (.uPi (shift A)
    (.uPi (.uEl (.app (.app (shift (shift R)) (.var 1)) (.var 0)))
      (.uEl (.squash (.path (.ElU (shift (shift (shift B))))
        (.app (shift (shift (shift f))) (.var 2))
        (.app (shift (shift (shift f))) (.var 1)))))))

def uAccIntroArgTy (A R a : Term) : Term :=
  .uPi A (.uPi (.uEl (.app (.app (shift R) (.var 0)) (shift a)))
    (.uEl (.acc (shift (shift A)) (shift (shift R)) (.var 1))))

def uAccStepTy (A R P : Term) : Term :=
  .uPi A
    (.uPi (uAccIntroArgTy (shift A) (shift R) (.var 0))
      (.uPi (.uPi (shift (shift A))
              (.uPi (.uEl (.app (.app (shift (shift (shift R))) (.var 0)) (.var 2)))
                (ren (fun | 0 => 1 | n + 1 => n + 4) P)))
        (ren (fun | 0 => 2 | n + 1 => n + 3) P)))

def accRecCall (A R P a f step : Term) : Term :=
  .lam (.ElU A) (.lam (.ElU (.uEl (.app (.app (shift R) (.var 0)) (shift a))))
    (.accRec (shift (shift A)) (shift (shift R)) (ren (liftRen (fun n => n + 2)) P)
      (.var 1) (.app (.app (shift (shift f)) (.var 1)) (.var 0)) (shift (shift step))))

def lookup : Ctx → Nat → Option Term
  | [], _ => none
  | A :: _, 0 => some (shift A)
  | _ :: Δ, n + 1 => (lookup Δ n).map shift

theorem liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ x, liftRen ρ₁ x = liftRen ρ₂ x
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (h n)

theorem ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t, ren ρ₁ t = ren ρ₂ t := by
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var x => exact congrArg Term.var (h x)
  | type _ | U _ | V _ | vEmpty _ | uType _ | uOmega | uEmpty | uEmpty1 | uEmpty2
  | uUnit | uBool | uNat | omega | otrue | ofalse | empty | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => rfl
  | ElU A ih | vSet A ih | uEl A ih | uRec1 A ih | squash A ih | squashIn A ih
  | uIsSet A ih | trunc A ih | truncIn A ih | truncIsProp A ih | nsucc A ih | fst A ih | snd A ih | rec1 A ih
  | mkRec1 A ih | proj1 A ih =>
    dsimp only [ren]; rw [ih h]
  | uEmpty1Rec C e ih1 ih2 | uEmpty2Rec C e ih1 ih2 | uQuot C e ih1 ih2
  | squashOut C e ih1 ih2 | eps C e ih1 ih2 | emptyRec C e ih1 ih2
  | app C e ih1 ih2 | pair C e ih1 ih2 | refl C e ih1 ih2 =>
    dsimp only [ren]; rw [ih1 h, ih2 h]
  | uPi A B ih1 ih2 | uSigma A B ih1 ih2 | pi A B ih1 ih2 | lam A B ih1 ih2
  | sigma A B ih1 ih2 =>
    dsimp only [ren]; rw [ih1 h, ih2 (liftRen_ext h)]
  | uExt A B p ih1 ih2 ih3 | path A B p ih1 ih2 ih3 | qMk A B p ih1 ih2 ih3
  | acc A B p ih1 ih2 ih3 =>
    dsimp only [ren]; rw [ih1 h, ih2 h, ih3 h]
  | coeU A B p t ih1 ih2 ih3 ih4 | boolExt A B p t ih1 ih2 ih3 ih4
  | pathSym A B p t ih1 ih2 ih3 ih4 | accIn A B p t ih1 ih2 ih3 ih4 =>
    dsimp only [ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h]
  | omegaRec C t f p ihC iht ihf ihp | boolRec C t f p ihC iht ihf ihp
  | natRec C t f p ihC iht ihf ihp =>
    dsimp only [ren]; rw [ihC (liftRen_ext h), iht h, ihf h, ihp h]
  | transportBetaPath A P a u ihA ihP iha ihu =>
    dsimp only [ren]; rw [ihA h, ihP (liftRen_ext h), iha h, ihu h]
  | qSound A R a b h' ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h]
  | pathTrans A a b c p q ih1 ih2 ih3 ih4 ih5 ih6
  | qLift A a b c p q ih1 ih2 ih3 ih4 ih5 ih6
  | qBetaPath A a b c p q ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h, ih6 h]
  | transport A P a b q u ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren]; rw [ih1 h, ih2 (liftRen_ext h), ih3 h, ih4 h, ih5 h, ih6 h]
  | accRec A R P a h' step ih1 ih2 ih3 ih4 ih5 ih6
  | accBetaPath A R P a h' step ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren]; rw [ih1 h, ih2 h, ih3 (liftRen_ext h), ih4 h, ih5 h, ih6 h]

theorem liftSub_ext {σ₁ σ₂ : Nat → Term} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, liftSub σ₁ x = liftSub σ₂ x
  | 0 => rfl
  | n + 1 => congrArg shift (h n)

theorem subst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t, subst σ₁ t = subst σ₂ t := by
  intro t
  induction t generalizing σ₁ σ₂ with
  | var x => exact h x
  | type _ | U _ | V _ | vEmpty _ | uType _ | uOmega | uEmpty | uEmpty1 | uEmpty2
  | uUnit | uBool | uNat | omega | otrue | ofalse | empty | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => rfl
  | ElU A ih | vSet A ih | uEl A ih | uRec1 A ih | squash A ih | squashIn A ih
  | uIsSet A ih | trunc A ih | truncIn A ih | truncIsProp A ih | nsucc A ih | fst A ih | snd A ih | rec1 A ih
  | mkRec1 A ih | proj1 A ih =>
    dsimp only [subst]; rw [ih h]
  | uEmpty1Rec C e ih1 ih2 | uEmpty2Rec C e ih1 ih2 | uQuot C e ih1 ih2
  | squashOut C e ih1 ih2 | eps C e ih1 ih2 | emptyRec C e ih1 ih2
  | app C e ih1 ih2 | pair C e ih1 ih2 | refl C e ih1 ih2 =>
    dsimp only [subst]; rw [ih1 h, ih2 h]
  | uPi A B ih1 ih2 | uSigma A B ih1 ih2 | pi A B ih1 ih2 | lam A B ih1 ih2
  | sigma A B ih1 ih2 =>
    dsimp only [subst]; rw [ih1 h, ih2 (liftSub_ext h)]
  | uExt A B p ih1 ih2 ih3 | path A B p ih1 ih2 ih3 | qMk A B p ih1 ih2 ih3
  | acc A B p ih1 ih2 ih3 =>
    dsimp only [subst]; rw [ih1 h, ih2 h, ih3 h]
  | coeU A B p t ih1 ih2 ih3 ih4 | boolExt A B p t ih1 ih2 ih3 ih4
  | pathSym A B p t ih1 ih2 ih3 ih4 | accIn A B p t ih1 ih2 ih3 ih4 =>
    dsimp only [subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h]
  | omegaRec C t f p ihC iht ihf ihp | boolRec C t f p ihC iht ihf ihp
  | natRec C t f p ihC iht ihf ihp =>
    dsimp only [subst]; rw [ihC (liftSub_ext h), iht h, ihf h, ihp h]
  | transportBetaPath A P a u ihA ihP iha ihu =>
    dsimp only [subst]; rw [ihA h, ihP (liftSub_ext h), iha h, ihu h]
  | qSound A R a b h' ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h]
  | pathTrans A a b c p q ih1 ih2 ih3 ih4 ih5 ih6
  | qLift A a b c p q ih1 ih2 ih3 ih4 ih5 ih6
  | qBetaPath A a b c p q ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [subst]; rw [ih1 h, ih2 h, ih3 h, ih4 h, ih5 h, ih6 h]
  | transport A P a b q u ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [subst]; rw [ih1 h, ih2 (liftSub_ext h), ih3 h, ih4 h, ih5 h, ih6 h]
  | accRec A R P a h' step ih1 ih2 ih3 ih4 ih5 ih6
  | accBetaPath A R P a h' step ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [subst]; rw [ih1 h, ih2 h, ih3 (liftSub_ext h), ih4 h, ih5 h, ih6 h]

theorem ren_El (ρ : Nat → Nat) (p : Term) : ren ρ (El p) = El (ren ρ p) := rfl
theorem subst_El (σ : Nat → Term) (p : Term) : subst σ (El p) = El (subst σ p) := rfl

private theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ x, liftRen ρ₁ (liftRen ρ₂ x) = liftRen (fun y => ρ₁ (ρ₂ y)) x
  | 0 => rfl
  | _ + 1 => rfl

theorem ren_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ t, ren ρ₁ (ren ρ₂ t) = ren (fun x => ρ₁ (ρ₂ x)) t := by
  intro t
  induction t generalizing ρ₁ ρ₂ with
  | var x => rfl
  | type _ | U _ | V _ | vEmpty _ | uType _ | uOmega | uEmpty | uEmpty1 | uEmpty2
  | uUnit | uBool | uNat | omega | otrue | ofalse | empty | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => rfl
  | ElU _ ih | vSet _ ih | uEl _ ih | uRec1 _ ih | squash _ ih | squashIn _ ih
  | uIsSet _ ih | trunc _ ih | truncIn _ ih | truncIsProp _ ih | nsucc _ ih | fst _ ih
  | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih =>
    dsimp only [ren]; rw [ih]
  | uEmpty1Rec _ _ ih1 ih2 | uEmpty2Rec _ _ ih1 ih2 | uQuot _ _ ih1 ih2
  | squashOut _ _ ih1 ih2 | eps _ _ ih1 ih2 | emptyRec _ _ ih1 ih2
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
    dsimp only [ren]; rw [ih1, ih2]
  | uPi _ _ ih1 ih2 | uSigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | sigma _ _ ih1 ih2 =>
    dsimp only [ren]; rw [ih1, ih2, ren_ext (liftRen_comp ρ₁ ρ₂)]
  | uExt _ _ _ ih1 ih2 ih3 | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3
  | acc _ _ _ ih1 ih2 ih3 =>
    dsimp only [ren]; rw [ih1, ih2, ih3]
  | coeU _ _ _ _ ih1 ih2 ih3 ih4 | boolExt _ _ _ _ ih1 ih2 ih3 ih4
  | pathSym _ _ _ _ ih1 ih2 ih3 ih4 | accIn _ _ _ _ ih1 ih2 ih3 ih4 =>
    dsimp only [ren]; rw [ih1, ih2, ih3, ih4]
  | omegaRec _ _ _ _ ihC iht ihf ihp | boolRec _ _ _ _ ihC iht ihf ihp
  | natRec _ _ _ _ ihC iht ihf ihp =>
    dsimp only [ren]; rw [ihC, ren_ext (liftRen_comp ρ₁ ρ₂), iht, ihf, ihp]
  | transportBetaPath _ _ _ _ ihA ihP iha ihu =>
    dsimp only [ren]; rw [ihA, ihP, ren_ext (liftRen_comp ρ₁ ρ₂), iha, ihu]
  | qSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [ren]; rw [ih1, ih2, ih3, ih4, ih5]
  | pathTrans _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren]; rw [ih1, ih2, ren_ext (liftRen_comp ρ₁ ρ₂), ih3, ih4, ih5, ih6]
  | accRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | accBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren]; rw [ih1, ih2, ih3, ren_ext (liftRen_comp ρ₁ ρ₂), ih4, ih5, ih6]

private theorem liftSub_comp_liftRen (σ : Nat → Term) (ρ : Nat → Nat) :
    ∀ x, liftSub σ (liftRen ρ x) = liftSub (fun y => σ (ρ y)) x
  | 0 => rfl
  | _ + 1 => rfl

theorem subst_ren (σ : Nat → Term) (ρ : Nat → Nat) :
    ∀ t, subst σ (ren ρ t) = subst (fun x => σ (ρ x)) t := by
  intro t
  induction t generalizing σ ρ with
  | var x => rfl
  | type _ | U _ | V _ | vEmpty _ | uType _ | uOmega | uEmpty | uEmpty1 | uEmpty2
  | uUnit | uBool | uNat | omega | otrue | ofalse | empty | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => rfl
  | ElU _ ih | vSet _ ih | uEl _ ih | uRec1 _ ih | squash _ ih | squashIn _ ih
  | uIsSet _ ih | trunc _ ih | truncIn _ ih | truncIsProp _ ih | nsucc _ ih | fst _ ih
  | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih =>
    dsimp only [ren, subst]; rw [ih]
  | uEmpty1Rec _ _ ih1 ih2 | uEmpty2Rec _ _ ih1 ih2 | uQuot _ _ ih1 ih2
  | squashOut _ _ ih1 ih2 | eps _ _ ih1 ih2 | emptyRec _ _ ih1 ih2
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
    dsimp only [ren, subst]; rw [ih1, ih2]
  | uPi _ _ ih1 ih2 | uSigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | sigma _ _ ih1 ih2 =>
    dsimp only [ren, subst]; rw [ih1, ih2, subst_ext (liftSub_comp_liftRen σ ρ)]
  | uExt _ _ _ ih1 ih2 ih3 | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3
  | acc _ _ _ ih1 ih2 ih3 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3]
  | coeU _ _ _ _ ih1 ih2 ih3 ih4 | boolExt _ _ _ _ ih1 ih2 ih3 ih4
  | pathSym _ _ _ _ ih1 ih2 ih3 ih4 | accIn _ _ _ _ ih1 ih2 ih3 ih4 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, ih4]
  | omegaRec _ _ _ _ ihC iht ihf ihp | boolRec _ _ _ _ ihC iht ihf ihp
  | natRec _ _ _ _ ihC iht ihf ihp =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_comp_liftRen σ ρ), iht, ihf, ihp]
  | transportBetaPath _ _ _ _ ihA ihP iha ihu =>
    dsimp only [ren, subst]; rw [ihA, ihP, subst_ext (liftSub_comp_liftRen σ ρ), iha, ihu]
  | qSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | pathTrans _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren, subst]; rw [ih1, ih2, subst_ext (liftSub_comp_liftRen σ ρ), ih3, ih4, ih5, ih6]
  | accRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | accBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, subst_ext (liftSub_comp_liftRen σ ρ), ih4, ih5, ih6]

private theorem liftSub_var : ∀ x, liftSub Term.var x = Term.var x
  | 0 => rfl
  | _ + 1 => rfl

theorem subst_id : ∀ t, subst Term.var t = t := by
  intro t
  induction t with
  | var _ => rfl
  | type _ | U _ | V _ | vEmpty _ | uType _ | uOmega | uEmpty | uEmpty1 | uEmpty2
  | uUnit | uBool | uNat | omega | otrue | ofalse | empty | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => rfl
  | ElU _ ih | vSet _ ih | uEl _ ih | uRec1 _ ih | squash _ ih | squashIn _ ih
  | uIsSet _ ih | trunc _ ih | truncIn _ ih | truncIsProp _ ih | nsucc _ ih | fst _ ih
  | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih =>
    dsimp only [subst]; rw [ih]
  | uEmpty1Rec _ _ ih1 ih2 | uEmpty2Rec _ _ ih1 ih2 | uQuot _ _ ih1 ih2
  | squashOut _ _ ih1 ih2 | eps _ _ ih1 ih2 | emptyRec _ _ ih1 ih2
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
    dsimp only [subst]; rw [ih1, ih2]
  | uPi _ _ ih1 ih2 | uSigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | sigma _ _ ih1 ih2 =>
    dsimp only [subst]; rw [ih1, subst_ext liftSub_var, ih2]
  | uExt _ _ _ ih1 ih2 ih3 | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3
  | acc _ _ _ ih1 ih2 ih3 =>
    dsimp only [subst]; rw [ih1, ih2, ih3]
  | coeU _ _ _ _ ih1 ih2 ih3 ih4 | boolExt _ _ _ _ ih1 ih2 ih3 ih4
  | pathSym _ _ _ _ ih1 ih2 ih3 ih4 | accIn _ _ _ _ ih1 ih2 ih3 ih4 =>
    dsimp only [subst]; rw [ih1, ih2, ih3, ih4]
  | omegaRec _ _ _ _ ihC iht ihf ihp | boolRec _ _ _ _ ihC iht ihf ihp
  | natRec _ _ _ _ ihC iht ihf ihp =>
    dsimp only [subst]; rw [subst_ext liftSub_var, ihC, iht, ihf, ihp]
  | transportBetaPath _ _ _ _ ihA ihP iha ihu =>
    dsimp only [subst]; rw [ihA, subst_ext liftSub_var, ihP, iha, ihu]
  | qSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | pathTrans _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [subst]; rw [ih1, subst_ext liftSub_var, ih2, ih3, ih4, ih5, ih6]
  | accRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | accBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [subst]; rw [ih1, ih2, subst_ext liftSub_var, ih3, ih4, ih5, ih6]

theorem subst0_shift (a t : Term) : subst0 a (shift t) = t := by
  dsimp only [subst0, shift]; rw [subst_ren]; exact subst_id t

theorem subst0_var0_ren_liftSucc (t : Term) :
    subst0 (.var 0) (ren (liftRen (· + 1)) t) = t := by
  dsimp only [subst0]; rw [subst_ren]
  have h : ∀ x, sub0 (.var 0) (liftRen (· + 1) x) = .var x := by
    intro x; cases x <;> rfl
  rw [subst_ext h]; exact subst_id t

private theorem liftSub_ren_comm (ρ : Nat → Nat) (σ : Nat → Term) :
    ∀ x, ren (liftRen ρ) (liftSub σ x) = liftSub (fun y => ren ρ (σ y)) x
  | 0 => rfl
  | n + 1 => by
      dsimp only [liftSub, shift]
      rw [ren_comp, ren_comp]
      rfl

theorem ren_subst (ρ : Nat → Nat) (σ : Nat → Term) :
    ∀ t, ren ρ (subst σ t) = subst (fun x => ren ρ (σ x)) t := by
  intro t
  induction t generalizing ρ σ with
  | var _ => rfl
  | type _ | U _ | V _ | vEmpty _ | uType _ | uOmega | uEmpty | uEmpty1 | uEmpty2
  | uUnit | uBool | uNat | omega | otrue | ofalse | empty | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => rfl
  | ElU _ ih | vSet _ ih | uEl _ ih | uRec1 _ ih | squash _ ih | squashIn _ ih
  | uIsSet _ ih | trunc _ ih | truncIn _ ih | truncIsProp _ ih | nsucc _ ih | fst _ ih
  | snd _ ih | rec1 _ ih | mkRec1 _ ih | proj1 _ ih =>
    dsimp only [ren, subst]; rw [ih]
  | uEmpty1Rec _ _ ih1 ih2 | uEmpty2Rec _ _ ih1 ih2 | uQuot _ _ ih1 ih2
  | squashOut _ _ ih1 ih2 | eps _ _ ih1 ih2 | emptyRec _ _ ih1 ih2
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | refl _ _ ih1 ih2 =>
    dsimp only [ren, subst]; rw [ih1, ih2]
  | uPi _ _ ih1 ih2 | uSigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | sigma _ _ ih1 ih2 =>
    dsimp only [ren, subst]; rw [ih1, ih2, subst_ext (liftSub_ren_comm ρ σ)]
  | uExt _ _ _ ih1 ih2 ih3 | path _ _ _ ih1 ih2 ih3 | qMk _ _ _ ih1 ih2 ih3
  | acc _ _ _ ih1 ih2 ih3 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3]
  | coeU _ _ _ _ ih1 ih2 ih3 ih4 | boolExt _ _ _ _ ih1 ih2 ih3 ih4
  | pathSym _ _ _ _ ih1 ih2 ih3 ih4 | accIn _ _ _ _ ih1 ih2 ih3 ih4 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, ih4]
  | omegaRec _ _ _ _ ihC iht ihf ihp | boolRec _ _ _ _ ihC iht ihf ihp
  | natRec _ _ _ _ ihC iht ihf ihp =>
    dsimp only [ren, subst]; rw [ihC, subst_ext (liftSub_ren_comm ρ σ), iht, ihf, ihp]
  | transportBetaPath _ _ _ _ ihA ihP iha ihu =>
    dsimp only [ren, subst]; rw [ihA, ihP, subst_ext (liftSub_ren_comm ρ σ), iha, ihu]
  | qSound _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | pathTrans _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qLift _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | qBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | transport _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren, subst]; rw [ih1, ih2, subst_ext (liftSub_ren_comm ρ σ), ih3, ih4, ih5, ih6]
  | accRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6
  | accBetaPath _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [ren, subst]; rw [ih1, ih2, ih3, subst_ext (liftSub_ren_comm ρ σ), ih4, ih5, ih6]

theorem subst_isProp (σ : Nat → Term) (A : Term) :
    subst σ (isProp A) = isProp (subst σ A) := by
  dsimp only [isProp, subst]
  have h1 : subst (liftSub σ) (shift A) = shift (subst σ A) := by
    dsimp only [shift]; rw [subst_ren, ren_subst]; rfl
  have h2 : subst (liftSub (liftSub σ)) (shift (shift A)) = shift (shift (subst σ A)) := by
    dsimp only [shift]; rw [subst_ren, subst_ren, ren_subst, ren_subst]; rfl
  rw [h1, h2]
  rfl

/-! ### Typing (`HasTypeCS`) and Judgmental Conversion (`ConvCS`) in `CcttS` -/

mutual
  inductive HasTypeCS : Ctx → Term → Term → Prop
    | var {Δ x A} :
        lookup Δ x = some A →
        HasTypeCS Δ (.var x) A
    | weaken {Δ t A B} :
        HasTypeCS Δ t A →
        HasTypeCS (B :: Δ) (shift t) (shift A)
    | weaken1 {Δ A C t B} :
        HasTypeCS (A :: Δ) t B →
        HasTypeCS (shift A :: C :: Δ) (ren (liftRen (· + 1)) t) (ren (liftRen (· + 1)) B)
    | type {Δ u} :
        HasTypeCS Δ (.type u) (.type (u + 1))
    -- Coded iterative-set universe `U`, `ElU`, `V`, `vSet`, `uExt`, `coeU`
    | U {Δ u} :
        HasTypeCS Δ (.U u) (.type (u + 1))
    | ElU {Δ A u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ (.ElU A) (.type u)
    | V {Δ u} :
        HasTypeCS Δ (.V u) (.type (u + 1))
    | vEmpty {Δ u} :
        HasTypeCS Δ (.vEmpty u) (.V u)
    | vSet {Δ A u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ (.vSet A) (.V u)
    | uExt {Δ A B p u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ B (.U u) →
        HasTypeCS Δ p (.path (.V u) (.vSet A) (.vSet B)) →
        HasTypeCS Δ (.uExt A B p) (.path (.U u) A B)
    | coeU {Δ A B p t u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ B (.U u) →
        HasTypeCS Δ p (.path (.U u) A B) →
        HasTypeCS Δ t (.ElU A) →
        HasTypeCS Δ (.coeU A B p t) (.ElU B)
    -- Coded type formers in `U`
    | uType {Δ u} :
        HasTypeCS Δ (.uType u) (.U (u + 1))
    | uOmega {Δ} :
        HasTypeCS Δ .uOmega (.U 0)
    | uEl {Δ p} :
        HasTypeCS Δ p .omega →
        HasTypeCS Δ (.uEl p) (.U 0)
    | uEmpty {Δ} :
        HasTypeCS Δ .uEmpty (.U 0)
    | uEmpty1 {Δ} :
        HasTypeCS Δ .uEmpty1 (.U 0)
    | uEmpty1Rec {Δ C e u} :
        HasTypeCS Δ C (.type u) →
        HasTypeCS Δ e (.ElU .uEmpty1) →
        HasTypeCS Δ (.uEmpty1Rec C e) C
    | uEmpty2 {Δ} :
        HasTypeCS Δ .uEmpty2 (.U 0)
    | uEmpty2Rec {Δ C e u} :
        HasTypeCS Δ C (.type u) →
        HasTypeCS Δ e (.ElU .uEmpty2) →
        HasTypeCS Δ (.uEmpty2Rec C e) C
    | uUnit {Δ} :
        HasTypeCS Δ .uUnit (.U 0)
    | uBool {Δ} :
        HasTypeCS Δ .uBool (.U 0)
    | uNat {Δ} :
        HasTypeCS Δ .uNat (.U 0)
    | uPi {Δ A B u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS (.ElU A :: Δ) B (.U v) →
        HasTypeCS Δ (.uPi A B) (.U (max u v))
    | uSigma {Δ A B u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS (.ElU A :: Δ) B (.U v) →
        HasTypeCS Δ (.uSigma A B) (.U (max u v))
    | uRec1 {Δ A u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ (.uRec1 A) (.U u)
    | uQuot {Δ A R u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ (.uQuot A R) (.U u)
    -- Strict propositions `Ω` & `lem`-powered `squash`
    | omega {Δ} :
        HasTypeCS Δ .omega (.type 0)
    | otrue {Δ} :
        HasTypeCS Δ .otrue .omega
    | ofalse {Δ} :
        HasTypeCS Δ .ofalse .omega
    | omegaRec {Δ C t f p v} :
        HasTypeCS (.omega :: Δ) C (.type v) →
        HasTypeCS Δ t (subst0 .otrue C) →
        HasTypeCS Δ f (subst0 .ofalse C) →
        HasTypeCS Δ p .omega →
        HasTypeCS Δ (.omegaRec C t f p) (subst0 p C)
    | squash {Δ A u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ (.squash A) .omega
    | squashIn {Δ A a u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ a A →
        HasTypeCS Δ (.squashIn a) (El (.squash A))
    | squashOut {Δ A hp h u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ hp (isProp A) →
        HasTypeCS Δ h (El (.squash A)) →
        HasTypeCS Δ (.squashOut A h) A
    | boolExt {Δ p q hpq hqp} :
        HasTypeCS Δ p .omega →
        HasTypeCS Δ q .omega →
        HasTypeCS Δ hpq (.ElU (uArrow (.uEl p) (.uEl q))) →
        HasTypeCS Δ hqp (.ElU (uArrow (.uEl q) (.uEl p))) →
        HasTypeCS Δ (.boolExt p q hpq hqp) (.path .omega p q)
    -- Coded-set hSet witness, truncation, & global Hilbert choice `eps`
    | uIsSet {Δ A u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ (.uIsSet A) (isSet (.ElU A))
    | trunc {Δ A u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ (.trunc A) (.type u)
    | truncIn {Δ A a u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ a A →
        HasTypeCS Δ (.truncIn a) (.trunc A)
    | truncIsProp {Δ A u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ (.truncIsProp A) (isProp (.trunc A))
    | eps {Δ A h u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ h (.trunc (.ElU A)) →
        HasTypeCS Δ (.eps A h) (.ElU A)
    -- Base types & Π / Σ / rec1
    | empty {Δ} :
        HasTypeCS Δ .empty (.type 0)
    | emptyRec {Δ C e u} :
        HasTypeCS Δ C (.type u) →
        HasTypeCS Δ e .empty →
        HasTypeCS Δ (.emptyRec C e) C
    | unit {Δ} :
        HasTypeCS Δ .unit (.type 0)
    | unitTT {Δ} :
        HasTypeCS Δ .unitTT .unit
    | bool {Δ} :
        HasTypeCS Δ .bool (.type 0)
    | btrue {Δ} :
        HasTypeCS Δ .btrue .bool
    | bfalse {Δ} :
        HasTypeCS Δ .bfalse .bool
    | boolRec {Δ C t f b v} :
        HasTypeCS (.bool :: Δ) C (.type v) →
        HasTypeCS Δ t (subst0 .btrue C) →
        HasTypeCS Δ f (subst0 .bfalse C) →
        HasTypeCS Δ b .bool →
        HasTypeCS Δ (.boolRec C t f b) (subst0 b C)
    | nat {Δ} :
        HasTypeCS Δ .nat (.type 0)
    | nzero {Δ} :
        HasTypeCS Δ .nzero .nat
    | nsucc {Δ n} :
        HasTypeCS Δ n .nat →
        HasTypeCS Δ (.nsucc n) .nat
    | natRec {Δ C z s n v} :
        HasTypeCS (.ElU .uNat :: Δ) C (.U v) →
        HasTypeCS Δ z (.ElU (subst0 .nzero C)) →
        HasTypeCS Δ s (.ElU (.uPi .uNat (.uPi C (natStepTarget C)))) →
        HasTypeCS Δ n .nat →
        HasTypeCS Δ (.natRec (.ElU C) z s n) (.ElU (subst0 n C))
    | pi {Δ A B u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) B (.type v) →
        HasTypeCS Δ (.pi A B) (.type (max u v))
    | lam {Δ A b B u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) b B →
        HasTypeCS Δ (.lam A b) (.pi A B)
    | app {Δ f a A B} :
        HasTypeCS Δ f (.pi A B) →
        HasTypeCS Δ a A →
        HasTypeCS Δ (.app f a) (subst0 a B)
    | sigma {Δ A B u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) B (.type v) →
        HasTypeCS Δ (.sigma A B) (.type (max u v))
    | pair {Δ A B a b u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) B (.type v) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b (subst0 a B) →
        HasTypeCS Δ (.pair a b) (.sigma A B)
    | fst {Δ p A B} :
        HasTypeCS Δ p (.sigma A B) →
        HasTypeCS Δ (.fst p) A
    | snd {Δ p A B} :
        HasTypeCS Δ p (.sigma A B) →
        HasTypeCS Δ (.snd p) (subst0 (.fst p) B)
    | rec1 {Δ A u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ (.rec1 A) (.type u)
    | mkRec1 {Δ a A} :
        HasTypeCS Δ a A →
        HasTypeCS Δ (.mkRec1 a) (.rec1 A)
    | proj1 {Δ r A} :
        HasTypeCS Δ r (.rec1 A) →
        HasTypeCS Δ (.proj1 r) A
    -- Cubical paths & transport (with path-valued β on squashed-Eq transport)
    | path {Δ A a b u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b A →
        HasTypeCS Δ (.path A a b) (.type u)
    | refl {Δ A a u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ a A →
        HasTypeCS Δ (.refl A a) (.path A a a)
    | pathSym {Δ A a b p u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b A →
        HasTypeCS Δ p (.path A a b) →
        HasTypeCS Δ (.pathSym A a b p) (.path A b a)
    | pathTrans {Δ A a b c p q u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b A →
        HasTypeCS Δ c A →
        HasTypeCS Δ p (.path A a b) →
        HasTypeCS Δ q (.path A b c) →
        HasTypeCS Δ (.pathTrans A a b c p q) (.path A a c)
    | transport {Δ A P a b q uTerm u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) P (.type v) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b A →
        HasTypeCS Δ q (.path A a b) →
        HasTypeCS Δ uTerm (subst0 a P) →
        HasTypeCS Δ (.transport A P a b q uTerm) (subst0 b P)
    | transportBetaPath {Δ A P a hp uTerm u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) P (.type v) →
        HasTypeCS Δ a A →
        HasTypeCS Δ hp (isProp (.path A a a)) →
        HasTypeCS Δ uTerm (subst0 a P) →
        HasTypeCS Δ (.transportBetaPath A P a uTerm)
          (.path (subst0 a P)
            (.transport A P a a (.squashOut (.path A a a) (.squashIn (.refl A a))) uTerm)
            uTerm)
    -- 0-truncated HIT quotients (path-valued β!)
    | qMk {Δ A R a u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ (.qMk A R a) (.ElU (.uQuot A R))
    | qLift {Δ A R B f resp q u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ B (.U v) →
        HasTypeCS Δ f (.ElU (uArrow A B)) →
        HasTypeCS Δ resp (.ElU (uQuotRespTy A R B f)) →
        HasTypeCS Δ q (.ElU (.uQuot A R)) →
        HasTypeCS Δ (.qLift A R B f resp q) (.ElU B)
    | qSound {Δ A R a b h u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ b (.ElU A) →
        HasTypeCS Δ h (.ElU (.uEl (.app (.app R a) b))) →
        HasTypeCS Δ (.qSound A R a b h) (.path (.ElU (.uQuot A R)) (.qMk A R a) (.qMk A R b))
    | qBetaPath {Δ A R B f resp a u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ B (.U v) →
        HasTypeCS Δ f (.ElU (uArrow A B)) →
        HasTypeCS Δ resp (.ElU (uQuotRespTy A R B f)) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ (.qBetaPath A R B f resp a)
          (.path (.ElU B) (.qLift A R B f resp (.qMk A R a)) (.app f a))
    -- Accessibility (path-valued β!)
    | acc {Δ A R a u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ (.acc A R a) .omega
    | accIn {Δ A R a f u} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ f (.ElU (uAccIntroArgTy A R a)) →
        HasTypeCS Δ (.accIn A R a f) (El (.acc A R a))
    | accRec {Δ A R P a h step u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS (.ElU A :: Δ) P (.U v) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ h (El (.acc A R a)) →
        HasTypeCS Δ step (.ElU (uAccStepTy A R P)) →
        HasTypeCS Δ (.accRec A R P a h step) (subst0 a (.ElU P))
    | accBetaPath {Δ A R P a f step u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS Δ R (.ElU (uRelTy A)) →
        HasTypeCS (.ElU A :: Δ) P (.U v) →
        HasTypeCS Δ a (.ElU A) →
        HasTypeCS Δ f (.ElU (uAccIntroArgTy A R a)) →
        HasTypeCS Δ step (.ElU (uAccStepTy A R P)) →
        HasTypeCS Δ (.accBetaPath A R P a f step)
          (.path (subst0 a (.ElU P))
            (.accRec A R P a (.accIn A R a f) step)
            (.app (.app (.app step a) f) (accRecCall A R P a f step)))
    | conv {Δ t A B u} :
        HasTypeCS Δ t A →
        ConvCS Δ A B (.type u) →
        HasTypeCS Δ t B
    | ctxConv {Δ A B t T u} :
        ConvCS Δ A B (.type u) →
        HasTypeCS (A :: Δ) t T →
        HasTypeCS (B :: Δ) t T

  /-- Judgmental conversion in `CcttS`:
      NOTE: does NOT include `qBeta`, `accBeta`, `eqRecBeta`, or primitive `El`-irrelevance! -/
  inductive ConvCS : Ctx → Term → Term → Term → Prop
    | refl {Δ t A} :
        HasTypeCS Δ t A →
        ConvCS Δ t t A
    | symm {Δ t u A} :
        ConvCS Δ t u A →
        ConvCS Δ u t A
    | trans {Δ t u v A} :
        ConvCS Δ t u A →
        ConvCS Δ u v A →
        ConvCS Δ t v A
    | conv_ty {Δ t u A B k} :
        ConvCS Δ t u A →
        ConvCS Δ A B (.type k) →
        ConvCS Δ t u B
    | ctxConv {Δ A B t t' T u} :
        ConvCS Δ A B (.type u) →
        ConvCS (A :: Δ) t t' T →
        ConvCS (B :: Δ) t t' T
    -- Decoding equations for `ElU` and iterative-set codes `vSet`
    | elU_uType {Δ u} :
        ConvCS Δ (.ElU (.uType u)) (.U u) (.type (u + 1))
    | elU_uOmega {Δ} :
        ConvCS Δ (.ElU .uOmega) .omega (.type 0)
    | elU_uEl {Δ p} :
        ConvCS Δ (.ElU (.uEl p)) (El p) (.type 0)
    | elU_uEmpty {Δ} :
        ConvCS Δ (.ElU .uEmpty) .empty (.type 0)
    | elU_uUnit {Δ} :
        ConvCS Δ (.ElU .uUnit) .unit (.type 0)
    | elU_uBool {Δ} :
        ConvCS Δ (.ElU .uBool) .bool (.type 0)
    | elU_uNat {Δ} :
        ConvCS Δ (.ElU .uNat) .nat (.type 0)
    | elU_uPi {Δ A B u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS (.ElU A :: Δ) B (.U v) →
        ConvCS Δ (.ElU (.uPi A B)) (.pi (.ElU A) (.ElU B)) (.type (max u v))
    | elU_uSigma {Δ A B u v} :
        HasTypeCS Δ A (.U u) →
        HasTypeCS (.ElU A :: Δ) B (.U v) →
        ConvCS Δ (.ElU (.uSigma A B)) (.sigma (.ElU A) (.ElU B)) (.type (max u v))
    | elU_uRec1 {Δ A u} :
        HasTypeCS Δ A (.U u) →
        ConvCS Δ (.ElU (.uRec1 A)) (.rec1 (.ElU A)) (.type u)
    /-- Both `uEmpty1` and `uEmpty2` have iterative-set code `vEmpty 0` in `V 0`
        (semantically justified by `IterSet.U_empty_set_eq`). -/
    | vSet_uEmpty1 {Δ} :
        ConvCS Δ (.vSet .uEmpty1) (.vEmpty 0) (.V 0)
    | vSet_uEmpty2 {Δ} :
        ConvCS Δ (.vSet .uEmpty2) (.vEmpty 0) (.V 0)
    -- Standard β-rules
    | beta_pi {Δ A b B a u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) b B →
        HasTypeCS Δ a A →
        ConvCS Δ (.app (.lam A b) a) (subst0 a b) (subst0 a B)
    | beta_fst {Δ A B a b u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) B (.type v) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b (subst0 a B) →
        ConvCS Δ (.fst (.pair a b)) a A
    | beta_snd {Δ A B a b u v} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS (A :: Δ) B (.type v) →
        HasTypeCS Δ a A →
        HasTypeCS Δ b (subst0 a B) →
        ConvCS Δ (.snd (.pair a b)) b (subst0 a B)
    | beta_proj1 {Δ a A} :
        HasTypeCS Δ a A →
        ConvCS Δ (.proj1 (.mkRec1 a)) a A
    | beta_omega_true {Δ C t f v} :
        HasTypeCS (.omega :: Δ) C (.type v) →
        HasTypeCS Δ t (subst0 .otrue C) →
        HasTypeCS Δ f (subst0 .ofalse C) →
        ConvCS Δ (.omegaRec C t f .otrue) t (subst0 .otrue C)
    | beta_omega_false {Δ C t f v} :
        HasTypeCS (.omega :: Δ) C (.type v) →
        HasTypeCS Δ t (subst0 .otrue C) →
        HasTypeCS Δ f (subst0 .ofalse C) →
        ConvCS Δ (.omegaRec C t f .ofalse) f (subst0 .ofalse C)
    | beta_bool_true {Δ C t f v} :
        HasTypeCS (.bool :: Δ) C (.type v) →
        HasTypeCS Δ t (subst0 .btrue C) →
        HasTypeCS Δ f (subst0 .bfalse C) →
        ConvCS Δ (.boolRec C t f .btrue) t (subst0 .btrue C)
    | beta_bool_false {Δ C t f v} :
        HasTypeCS (.bool :: Δ) C (.type v) →
        HasTypeCS Δ t (subst0 .btrue C) →
        HasTypeCS Δ f (subst0 .bfalse C) →
        ConvCS Δ (.boolRec C t f .bfalse) f (subst0 .bfalse C)
    | beta_nat_zero {Δ C z s v} :
        HasTypeCS (.ElU .uNat :: Δ) C (.U v) →
        HasTypeCS Δ z (.ElU (subst0 .nzero C)) →
        HasTypeCS Δ s (.ElU (.uPi .uNat (.uPi C (natStepTarget C)))) →
        ConvCS Δ (.natRec (.ElU C) z s .nzero) z (.ElU (subst0 .nzero C))
    | beta_nat_succ {Δ C z s n v} :
        HasTypeCS (.ElU .uNat :: Δ) C (.U v) →
        HasTypeCS Δ z (.ElU (subst0 .nzero C)) →
        HasTypeCS Δ s (.ElU (.uPi .uNat (.uPi C (natStepTarget C)))) →
        HasTypeCS Δ n .nat →
        ConvCS Δ (.natRec (.ElU C) z s (.nsucc n))
          (.app (.app s n) (.natRec (.ElU C) z s n)) (.ElU (subst0 (.nsucc n) C))
    -- η-rules (including `η_⊥`, NO primitive `El` irrelevance!)
    | pi_eta {Δ f A B u} :
        HasTypeCS Δ A (.type u) →
        HasTypeCS Δ f (.pi A B) →
        ConvCS Δ f (.lam A (.app (shift f) (.var 0))) (.pi A B)
    | sigma_eta {Δ p A B} :
        HasTypeCS Δ p (.sigma A B) →
        ConvCS Δ p (.pair (.fst p) (.snd p)) (.sigma A B)
    | rec1_eta {Δ r A} :
        HasTypeCS Δ r (.rec1 A) →
        ConvCS Δ r (.mkRec1 (.proj1 r)) (.rec1 A)
    | empty_eta {Δ u v} :
        HasTypeCS Δ u .empty →
        HasTypeCS Δ v .empty →
        ConvCS Δ u v .empty
    -- Congruences
    | cong_ElU {Δ A A' u} :
        ConvCS Δ A A' (.U u) →
        ConvCS Δ (.ElU A) (.ElU A') (.type u)
    | cong_uPi {Δ A A' B B' u v} :
        ConvCS Δ A A' (.U u) →
        ConvCS (.ElU A :: Δ) B B' (.U v) →
        ConvCS Δ (.uPi A B) (.uPi A' B') (.U (max u v))
    | cong_uSigma {Δ A A' B B' u v} :
        ConvCS Δ A A' (.U u) →
        ConvCS (.ElU A :: Δ) B B' (.U v) →
        ConvCS Δ (.uSigma A B) (.uSigma A' B') (.U (max u v))
    | cong_uRec1 {Δ A A' u} :
        ConvCS Δ A A' (.U u) →
        ConvCS Δ (.uRec1 A) (.uRec1 A') (.U u)
    | cong_uEl {Δ p p'} :
        ConvCS Δ p p' .omega →
        ConvCS Δ (.uEl p) (.uEl p') (.U 0)
    | cong_pi {Δ A A' B B' u v} :
        ConvCS Δ A A' (.type u) →
        ConvCS (A :: Δ) B B' (.type v) →
        ConvCS Δ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_lam {Δ A A' b b' B u} :
        ConvCS Δ A A' (.type u) →
        ConvCS (A :: Δ) b b' B →
        ConvCS Δ (.lam A b) (.lam A' b') (.pi A B)
    | cong_app {Δ f f' a a' A B} :
        ConvCS Δ f f' (.pi A B) →
        ConvCS Δ a a' A →
        ConvCS Δ (.app f a) (.app f' a') (subst0 a B)
    | cong_mkRec1 {Δ a a' A} :
        ConvCS Δ a a' A →
        ConvCS Δ (.mkRec1 a) (.mkRec1 a') (.rec1 A)
    | cong_path {Δ A A' a a' b b' u} :
        ConvCS Δ A A' (.type u) →
        ConvCS Δ a a' A →
        ConvCS Δ b b' A →
        ConvCS Δ (.path A a b) (.path A' a' b') (.type u)
end

/-! ### Derived Strict Proposition Layer in `CcttS` -/

def omegaDisc : Term := .omegaRec (.type 0) .unit .empty (.var 0)

def elTrue : Term :=
  .mkRec1 (.lam (.path .omega .otrue .ofalse)
    (.transport .omega omegaDisc .otrue .ofalse (.var 0) .unitTT))

theorem HasTypeCS.elTrue {Δ} : HasTypeCS Δ CcttS.elTrue (El .otrue) := by
  have hP : HasTypeCS (.omega :: .path .omega .otrue .ofalse :: Δ) omegaDisc (.type 0) :=
    .omegaRec .type .unit .empty (.var rfl)
  have hPtrue : ConvCS (.path .omega .otrue .ofalse :: Δ)
      (subst0 .otrue omegaDisc) .unit (.type 0) :=
    .beta_omega_true .type .unit .empty
  have hPfalse : ConvCS (.path .omega .otrue .ofalse :: Δ)
      (subst0 .ofalse omegaDisc) .empty (.type 0) :=
    .beta_omega_false .type .unit .empty
  have htr : HasTypeCS (.path .omega .otrue .ofalse :: Δ)
      (.transport .omega omegaDisc .otrue .ofalse (.var 0) .unitTT)
      (subst0 .ofalse omegaDisc) :=
    .transport .omega hP .otrue .ofalse (.var rfl) (.conv .unitTT (.symm hPtrue))
  exact .mkRec1 (.lam (.path .omega .otrue .ofalse) (.conv htr hPfalse))

def elFalseElim (C h : Term) : Term :=
  .emptyRec C (.app (.proj1 h) (.refl .omega .ofalse))

theorem HasTypeCS.elFalseElim {Δ C h u}
    (hC : HasTypeCS Δ C (.type u))
    (hh : HasTypeCS Δ h (El .ofalse)) :
    HasTypeCS Δ (CcttS.elFalseElim C h) C :=
  .emptyRec hC (.app (.proj1 hh) (.refl .omega .ofalse))

/-- **Judgmental proof irrelevance of `El p` in `CcttS`**, derived purely from
    `rec1_eta`, `pi_eta`, `empty_eta` (`η_⊥`), and congruence. -/
theorem el_proof_irrel {Δ p u v}
    (hp : HasTypeCS Δ p .omega)
    (hu : HasTypeCS Δ u (El p))
    (hv : HasTypeCS Δ v (El p)) :
    ConvCS Δ u v (El p) := by
  let A : Term := .path .omega p .ofalse
  have hA : HasTypeCS Δ A (.type 0) := .path .omega hp .ofalse
  have hpu : HasTypeCS Δ (.proj1 u) (.pi A .empty) := .proj1 hu
  have hpv : HasTypeCS Δ (.proj1 v) (.pi A .empty) := .proj1 hv
  have hxu : HasTypeCS (A :: Δ) (.app (shift (.proj1 u)) (.var 0)) .empty :=
    .app (hpu.weaken (B := A)) (.var rfl)
  have hxv : HasTypeCS (A :: Δ) (.app (shift (.proj1 v)) (.var 0)) .empty :=
    .app (hpv.weaken (B := A)) (.var rfl)
  have hbody : ConvCS (A :: Δ)
      (.app (shift (.proj1 u)) (.var 0))
      (.app (shift (.proj1 v)) (.var 0)) .empty := .empty_eta hxu hxv
  have hlam : ConvCS Δ
      (.lam A (.app (shift (.proj1 u)) (.var 0)))
      (.lam A (.app (shift (.proj1 v)) (.var 0)))
      (.pi A .empty) := .cong_lam (.refl hA) hbody
  have hproj : ConvCS Δ (.proj1 u) (.proj1 v) (.pi A .empty) :=
    .trans (.pi_eta hA hpu) (.trans hlam (.symm (.pi_eta hA hpv)))
  exact .trans (.rec1_eta hu) (.trans (.cong_mkRec1 hproj) (.symm (.rec1_eta hv)))

/-- **Derived `IsProp (Π x : A, El (P x))`**, proved purely from `el_proof_irrel`,
    `pi_eta`, `cong_lam`, and `refl` (zero new logic axioms!). -/
def piElIsPropTerm (A P : Term) : Term :=
  .lam (.pi A (El P))
    (.lam (shift (.pi A (El P)))
      (.refl (shift (shift (.pi A (El P)))) (.var 1)))

theorem HasTypeCS.piEl_isProp {Δ A P u}
    (hA : HasTypeCS Δ A (.type u))
    (hP : HasTypeCS (A :: Δ) P .omega) :
    HasTypeCS Δ (piElIsPropTerm A P) (isProp (.pi A (El P))) := by
  let T : Term := .pi A (El P)
  have hElP : HasTypeCS (A :: Δ) (El P) (.type 0) :=
    .rec1 (.pi (.path .omega hP .ofalse) .empty)
  have hT : HasTypeCS Δ T (.type (max u 0)) := .pi hA hElP
  have hT1 : HasTypeCS (T :: Δ) (shift T) (.type (max u 0)) := hT.weaken
  have hT2 : HasTypeCS (shift T :: T :: Δ) (shift (shift T)) (.type (max u 0)) := hT1.weaken
  have hA2 : HasTypeCS (shift T :: T :: Δ) (shift (shift A)) (.type u) := hA.weaken.weaken
  have hP2 : HasTypeCS (shift (shift A) :: shift T :: T :: Δ)
      (ren (liftRen (· + 1)) (ren (liftRen (· + 1)) P)) .omega :=
    hP.weaken1.weaken1
  have hf : HasTypeCS (shift T :: T :: Δ) (.var 1) (shift (shift T)) := .var rfl
  have hg : HasTypeCS (shift T :: T :: Δ) (.var 0) (shift (shift T)) := .var rfl
  have hfx0 : HasTypeCS (shift (shift A) :: shift T :: T :: Δ)
      (.app (shift (.var 1)) (.var 0))
      (subst0 (.var 0) (ren (liftRen (· + 1)) (El (ren (liftRen (· + 1)) (ren (liftRen (· + 1)) P))))) :=
    .app hf.weaken (.var rfl)
  have hgx0 : HasTypeCS (shift (shift A) :: shift T :: T :: Δ)
      (.app (shift (.var 0)) (.var 0))
      (subst0 (.var 0) (ren (liftRen (· + 1)) (El (ren (liftRen (· + 1)) (ren (liftRen (· + 1)) P))))) :=
    .app hg.weaken (.var rfl)
  rw [subst0_var0_ren_liftSucc] at hfx0 hgx0
  have hbody : ConvCS (shift (shift A) :: shift T :: T :: Δ)
      (.app (shift (.var 1)) (.var 0))
      (.app (shift (.var 0)) (.var 0))
      (El (ren (liftRen (· + 1)) (ren (liftRen (· + 1)) P))) :=
    el_proof_irrel hP2 hfx0 hgx0
  have hlam : ConvCS (shift T :: T :: Δ)
      (.lam (shift (shift A)) (.app (shift (.var 1)) (.var 0)))
      (.lam (shift (shift A)) (.app (shift (.var 0)) (.var 0)))
      (shift (shift T)) :=
    .cong_lam (.refl hA2) hbody
  have hfg : ConvCS (shift T :: T :: Δ) (.var 1) (.var 0) (shift (shift T)) :=
    .trans (.pi_eta hA2 hf) (.trans hlam (.symm (.pi_eta hA2 hg)))
  have hpathConv : ConvCS (shift T :: T :: Δ)
      (.path (shift (shift T)) (.var 1) (.var 1))
      (.path (shift (shift T)) (.var 1) (.var 0)) (.type (max u 0)) :=
    .cong_path (.refl hT2) (.refl hf) hfg
  exact .lam hT (.lam hT1 (.conv (.refl hT2 hf) hpathConv))

/-- **Derived `IsProp (Path (ElU A) a b)`** for any Aczel-coded set `A : U u`,
    obtained by applying `uIsSet A : IsSet (ElU A)` to `a` and `b`. -/
theorem HasTypeCS.uPath_isProp {Δ A a b u}
    (hAU : HasTypeCS Δ A (.U u))
    (ha : HasTypeCS Δ a (.ElU A))
    (hb : HasTypeCS Δ b (.ElU A)) :
    HasTypeCS Δ (.app (.app (.uIsSet A) a) b) (isProp (.path (.ElU A) a b)) := by
  have h1 := HasTypeCS.app (.uIsSet hAU) ha
  have hsub1 : subst0 a (.pi (shift (.ElU A)) (isProp (.path (shift (shift (.ElU A))) (.var 1) (.var 0)))) =
      .pi (.ElU A) (isProp (.path (shift (.ElU A)) (shift a) (.var 0))) := by
    dsimp only [subst0, subst]
    rw [subst_isProp]
    have hs1 : subst (sub0 a) (shift (.ElU A)) = .ElU A := subst0_shift a (.ElU A)
    have hs2 : subst (liftSub (sub0 a)) (shift (shift (.ElU A))) = shift (.ElU A) := by
      dsimp only [shift]; rw [subst_ren, subst_ren]
      have h : ∀ x, liftSub (sub0 a) ((x + 1) + 1) = ren (· + 1) (Term.var x) := fun _ => rfl
      rw [subst_ext h, ← ren_subst (· + 1) Term.var, subst_id]
    dsimp only [subst, liftSub, sub0]
    rw [hs1, hs2]
  rw [hsub1] at h1
  have h2 := HasTypeCS.app h1 hb
  have hsub2 : subst0 b (isProp (.path (shift (.ElU A)) (shift a) (.var 0))) =
      isProp (.path (.ElU A) a b) := by
    dsimp only [subst0]; rw [subst_isProp]
    dsimp only [subst]
    have hA' : subst (sub0 b) (shift (.ElU A)) = .ElU A := subst0_shift b (.ElU A)
    have ha' : subst (sub0 b) (shift a) = a := subst0_shift b a
    rw [hA', ha']
    rfl
  rw [hsub2] at h2
  exact h2

end CcttS

/-! ## Part 3: Forward Set-Theoretic Translation (`TransS`) — Theorem 2 -/

namespace TransS

/-- Syntactic forward translation `fwdS : CicS.Term → CcttS.Term`.
    Maps `CicS` types to iterative-set codes in `U`, `Prop` to `Ω`, `prf p` to `uEl p`,
    `Eq` to `squash (Path ...)`, `Quot` to `uQuot`, `Acc` to `acc`,
    `Nonempty` to `squash (trunc ...)`, and `Classical.choice` to `eps`. -/
def fwdS : CicS.Term → CcttS.Term
  | .var x => .var x
  | .type u => .uType u
  | .prop => .uOmega
  | .pTrue => .otrue
  | .pFalse => .ofalse
  | .pForall A P => .squash (.pi (.ElU (fwdS A)) (CcttS.El (fwdS P)))
  | .prf p => .uEl (fwdS p)
  | .prfTrue => CcttS.elTrue
  | .prfFalseElim C h => CcttS.elFalseElim (.ElU (fwdS C)) (fwdS h)
  | .pForallLam A b => .squashIn (.lam (.ElU (fwdS A)) (fwdS b))
  | .pForallApp A P f a =>
      .app (.squashOut (.pi (.ElU (fwdS A)) (CcttS.El (fwdS P))) (fwdS f)) (fwdS a)
  | .propext P Q hPQ hQP => .squashIn (.boolExt (fwdS P) (fwdS Q) (fwdS hPQ) (fwdS hQP))
  | .empty => .uEmpty
  | .emptyRec C e => .emptyRec (.ElU (fwdS C)) (fwdS e)
  | .empty1 => .uEmpty1
  | .empty1Rec C e => .uEmpty1Rec (.ElU (fwdS C)) (fwdS e)
  | .empty2 => .uEmpty2
  | .empty2Rec C e => .uEmpty2Rec (.ElU (fwdS C)) (fwdS e)
  | .unit => .uUnit
  | .unitTT => .unitTT
  | .bool => .uBool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec C t f b => .boolRec (.ElU (fwdS C)) (fwdS t) (fwdS f) (fwdS b)
  | .nat => .uNat
  | .nzero => .nzero
  | .nsucc n => .nsucc (fwdS n)
  | .natRec C z s n => .natRec (.ElU (fwdS C)) (fwdS z) (fwdS s) (fwdS n)
  | .pi A B => .uPi (fwdS A) (fwdS B)
  | .lam A b => .lam (.ElU (fwdS A)) (fwdS b)
  | .app f a => .app (fwdS f) (fwdS a)
  | .sigma A B => .uSigma (fwdS A) (fwdS B)
  | .pair a b => .pair (fwdS a) (fwdS b)
  | .fst p => .fst (fwdS p)
  | .snd p => .snd (fwdS p)
  | .rec1 A => .uRec1 (fwdS A)
  | .mkRec1 a => .mkRec1 (fwdS a)
  | .proj1 r => .proj1 (fwdS r)
  | .eq A a b => .squash (.path (.ElU (fwdS A)) (fwdS a) (fwdS b))
  | .refl A a => .squashIn (.refl (.ElU (fwdS A)) (fwdS a))
  | .eqRec A P a b q u =>
      .transport (.ElU (fwdS A)) (.ElU (fwdS P)) (fwdS a) (fwdS b)
        (.squashOut (.path (.ElU (fwdS A)) (fwdS a) (fwdS b)) (fwdS q)) (fwdS u)
  | .quot A R => .uQuot (fwdS A) (fwdS R)
  | .quotMk A R a => .qMk (fwdS A) (fwdS R) (fwdS a)
  | .quotLift A R B f resp q =>
      .qLift (fwdS A) (fwdS R) (fwdS B) (fwdS f) (fwdS resp) (fwdS q)
  | .quotSound A R a b h => .squashIn (.qSound (fwdS A) (fwdS R) (fwdS a) (fwdS b) (fwdS h))
  | .acc A R a => .acc (fwdS A) (fwdS R) (fwdS a)
  | .accIntro A R a f => .accIn (fwdS A) (fwdS R) (fwdS a) (fwdS f)
  | .accRec A R P a h step =>
      .accRec (fwdS A) (fwdS R) (fwdS P) (fwdS a) (fwdS h) (fwdS step)
  | .nonempty A => .squash (.trunc (.ElU (fwdS A)))
  | .nonemptyIntro _ a => .squashIn (.truncIn (fwdS a))
  | .choice A h => .eps (fwdS A) (.squashOut (.trunc (.ElU (fwdS A))) (fwdS h))

/-- Context translation: every `CicS` type `A` in `Γ` becomes `ElU (fwdS A)` in `CcttS`. -/
def fwdSCtx (Γ : CicS.Ctx) : CcttS.Ctx := Γ.map (fun A => .ElU (fwdS A))

theorem liftRen_eq (ρ : Nat → Nat) : ∀ x, CicS.liftRen ρ x = CcttS.liftRen ρ x
  | 0 => rfl
  | _ + 1 => rfl

theorem fwdS_ren (ρ : Nat → Nat) : ∀ t, fwdS (CicS.ren ρ t) = CcttS.ren ρ (fwdS t) := by
  intro t
  induction t generalizing ρ with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | prf p ih | nsucc p ih | fst p ih | snd p ih | rec1 p ih | mkRec1 p ih
  | proj1 p ih | nonempty p ih =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih]
  | prfFalseElim C e ih1 ih2 | emptyRec C e ih1 ih2 | empty1Rec C e ih1 ih2
  | empty2Rec C e ih1 ih2 | app C e ih1 ih2 | pair C e ih1 ih2 | refl C e ih1 ih2
  | quot C e ih1 ih2 | choice C e ih1 ih2 =>
    dsimp only [CicS.ren, fwdS, CcttS.elFalseElim, CcttS.ren]; rw [ih1, ih2]
  | nonemptyIntro _ e _ ih2 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih2]
  | pForall A B ih1 ih2 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2]
    exact congrArg (fun X => CcttS.Term.squash (.pi _ (CcttS.El X))) (CcttS.ren_ext (liftRen_eq ρ) (fwdS B))
  | pForallLam A b ih1 ih2 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2]
    exact congrArg (fun X => CcttS.Term.squashIn (.lam _ X)) (CcttS.ren_ext (liftRen_eq ρ) (fwdS b))
  | pForallApp A P f a ihA ihP ihf iha =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ihA, ihP, ihf, iha]
    exact congrArg (fun X => CcttS.Term.app (.squashOut (.pi _ (CcttS.El X)) _) _)
      (CcttS.ren_ext (liftRen_eq ρ) (fwdS P))
  | pi A B ih1 ih2 | lam A B ih1 ih2 | sigma A B ih1 ih2 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2]
    first
    | exact congrArg (CcttS.Term.uPi _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS B))
    | exact congrArg (CcttS.Term.lam _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS B))
    | exact congrArg (CcttS.Term.uSigma _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS B))
  | eq A a b ih1 ih2 ih3 | quotMk A a b ih1 ih2 ih3 | acc A a b ih1 ih2 ih3 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2, ih3]
  | propext P Q h1 h2 ih1 ih2 ih3 ih4 | accIntro P Q h1 h2 ih1 ih2 ih3 ih4 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2, ih3, ih4]
  | boolRec C t f b ihC iht ihf ihb | natRec C t f b ihC iht ihf ihb =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ihC, iht, ihf, ihb]
    first
    | exact congrArg (fun X => CcttS.Term.boolRec (.ElU X) _ _ _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS C))
    | exact congrArg (fun X => CcttS.Term.natRec (.ElU X) _ _ _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS C))
  | quotSound A R a b h ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2, ih3, ih4, ih5]
  | quotLift A R B f resp q ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | eqRec A P a b q u ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
    exact congrArg (fun X => CcttS.Term.transport _ (.ElU X) _ _ _ _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS P))
  | accRec A R P a h step ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [CicS.ren, fwdS, CcttS.ren]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
    exact congrArg (fun X => CcttS.Term.accRec _ _ X _ _ _) (CcttS.ren_ext (liftRen_eq ρ) (fwdS P))

theorem fwdS_shift (t : CicS.Term) : fwdS (CicS.shift t) = CcttS.shift (fwdS t) :=
  fwdS_ren (· + 1) t

theorem fwdS_liftSub (σ : Nat → CicS.Term) :
    ∀ x, fwdS (CicS.liftSub σ x) = CcttS.liftSub (fun n => fwdS (σ n)) x
  | 0 => rfl
  | n + 1 => fwdS_shift (σ n)

theorem fwdS_subst (σ : Nat → CicS.Term) :
    ∀ t, fwdS (CicS.subst σ t) = CcttS.subst (fun x => fwdS (σ x)) (fwdS t) := by
  intro t
  induction t generalizing σ with
  | var _ | type _ | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2
  | unit | unitTT | bool | btrue | bfalse | nat | nzero => rfl
  | prf p ih | nsucc p ih | fst p ih | snd p ih | rec1 p ih | mkRec1 p ih
  | proj1 p ih | nonempty p ih =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih]
  | prfFalseElim C e ih1 ih2 | emptyRec C e ih1 ih2 | empty1Rec C e ih1 ih2
  | empty2Rec C e ih1 ih2 | app C e ih1 ih2 | pair C e ih1 ih2 | refl C e ih1 ih2
  | quot C e ih1 ih2 | choice C e ih1 ih2 =>
    dsimp only [CicS.subst, fwdS, CcttS.elFalseElim, CcttS.subst]; rw [ih1, ih2]
  | nonemptyIntro _ e _ ih2 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih2]
  | pForall A B ih1 ih2 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2]
    exact congrArg (fun X => CcttS.Term.squash (.pi _ (CcttS.El X))) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS B))
  | pForallLam A b ih1 ih2 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2]
    exact congrArg (fun X => CcttS.Term.squashIn (.lam _ X)) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS b))
  | pForallApp A P f a ihA ihP ihf iha =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ihA, ihP, ihf, iha]
    exact congrArg (fun X => CcttS.Term.app (.squashOut (.pi _ (CcttS.El X)) _) _)
      (CcttS.subst_ext (fwdS_liftSub σ) (fwdS P))
  | pi A B ih1 ih2 | lam A B ih1 ih2 | sigma A B ih1 ih2 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2]
    first
    | exact congrArg (CcttS.Term.uPi _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS B))
    | exact congrArg (CcttS.Term.lam _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS B))
    | exact congrArg (CcttS.Term.uSigma _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS B))
  | eq A a b ih1 ih2 ih3 | quotMk A a b ih1 ih2 ih3 | acc A a b ih1 ih2 ih3 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2, ih3]
  | propext P Q h1 h2 ih1 ih2 ih3 ih4 | accIntro P Q h1 h2 ih1 ih2 ih3 ih4 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2, ih3, ih4]
  | boolRec C t f b ihC iht ihf ihb | natRec C t f b ihC iht ihf ihb =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ihC, iht, ihf, ihb]
    first
    | exact congrArg (fun X => CcttS.Term.boolRec (.ElU X) _ _ _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS C))
    | exact congrArg (fun X => CcttS.Term.natRec (.ElU X) _ _ _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS C))
  | quotSound A R a b h ih1 ih2 ih3 ih4 ih5 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2, ih3, ih4, ih5]
  | quotLift A R B f resp q ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
  | eqRec A P a b q u ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
    exact congrArg (fun X => CcttS.Term.transport _ (.ElU X) _ _ _ _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS P))
  | accRec A R P a h step ih1 ih2 ih3 ih4 ih5 ih6 =>
    dsimp only [CicS.subst, fwdS, CcttS.subst]; rw [ih1, ih2, ih3, ih4, ih5, ih6]
    exact congrArg (fun X => CcttS.Term.accRec _ _ X _ _ _) (CcttS.subst_ext (fwdS_liftSub σ) (fwdS P))

theorem fwdS_subst0 (a b : CicS.Term) :
    fwdS (CicS.subst0 a b) = CcttS.subst0 (fwdS a) (fwdS b) := by
  dsimp only [CicS.subst0, CcttS.subst0]; rw [fwdS_subst]
  apply CcttS.subst_ext
  intro x
  cases x <;> rfl

theorem fwdS_natStepTarget (C : CicS.Term) :
    fwdS (CicS.natStepTarget C) = CcttS.natStepTarget (fwdS C) := by
  dsimp only [CicS.natStepTarget, CcttS.natStepTarget]; rw [fwdS_subst]
  apply CcttS.subst_ext
  intro x
  cases x <;> rfl

theorem fwdS_arrow (A B : CicS.Term) :
    fwdS (CicS.arrow A B) = CcttS.uArrow (fwdS A) (fwdS B) := by
  dsimp only [CicS.arrow, CcttS.uArrow, fwdS]; rw [fwdS_shift]

theorem fwdS_relTy (A : CicS.Term) :
    fwdS (CicS.relTy A) = CcttS.uRelTy (fwdS A) := by
  dsimp only [CicS.relTy, CcttS.uRelTy]
  rw [fwdS_arrow, fwdS_arrow]; rfl

theorem fwdS_quotRespTy (A R B f : CicS.Term) :
    fwdS (CicS.quotRespTy A R B f) = CcttS.uQuotRespTy (fwdS A) (fwdS R) (fwdS B) (fwdS f) := by
  dsimp only [CicS.quotRespTy, CcttS.uQuotRespTy, fwdS]
  rw [fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift]

theorem fwdS_accIntroArgTy (A R a : CicS.Term) :
    fwdS (CicS.accIntroArgTy A R a) = CcttS.uAccIntroArgTy (fwdS A) (fwdS R) (fwdS a) := by
  dsimp only [CicS.accIntroArgTy, CcttS.uAccIntroArgTy, fwdS]
  rw [fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift]

theorem fwdS_accStepTy (A R P : CicS.Term) :
    fwdS (CicS.accStepTy A R P) = CcttS.uAccStepTy (fwdS A) (fwdS R) (fwdS P) := by
  dsimp only [CicS.accStepTy, CcttS.uAccStepTy, fwdS]
  rw [fwdS_accIntroArgTy, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift]
  rw [fwdS_ren, fwdS_ren]; rfl

theorem fwdS_accRecCall (A R P a f step : CicS.Term) :
    fwdS (CicS.accRecCall A R P a f step) =
      CcttS.accRecCall (fwdS A) (fwdS R) (fwdS P) (fwdS a) (fwdS f) (fwdS step) := by
  dsimp only [CicS.accRecCall, CcttS.accRecCall, fwdS]
  rw [fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift, fwdS_shift]
  rw [fwdS_ren]
  have hlift : ∀ x, CicS.liftRen (fun n => n + 2) x = CcttS.liftRen (fun n => n + 2) x :=
    liftRen_eq (fun n => n + 2)
  rw [CcttS.ren_ext hlift (fwdS P)]

theorem lookup_fwdSCtx {Γ : CicS.Ctx} {x : Nat} {A : CicS.Term}
    (h : CicS.lookup Γ x = some A) :
    CcttS.lookup (fwdSCtx Γ) x = some (.ElU (fwdS A)) := by
  induction Γ generalizing x A with
  | nil => cases h
  | cons B Γ ih =>
    cases x with
    | zero =>
      dsimp only [CicS.lookup] at h
      injection h with h
      subst h
      dsimp only [fwdSCtx, List.map, CcttS.lookup, CcttS.shift, CcttS.ren]
      rw [fwdS_shift]; rfl
    | succ n =>
      dsimp only [CicS.lookup] at h
      cases hln : CicS.lookup Γ n with
      | none => rw [hln] at h; cases h
      | some T =>
        rw [hln] at h
        dsimp only [Option.map] at h
        injection h with h
        subst h
        dsimp only [fwdSCtx, List.map, CcttS.lookup]
        change (CcttS.lookup (fwdSCtx Γ) n).map CcttS.shift = some (.ElU (fwdS (CicS.shift T)))
        rw [ih hln, fwdS_shift]; rfl

/-! ### Helper Conversion Lemmas in `CcttS` -/

private theorem elU_conv_type {Δ A u} (h : CcttS.HasTypeCS Δ A (.ElU (.uType u))) :
    CcttS.HasTypeCS Δ A (.U u) :=
  .conv h .elU_uType

private theorem elU_conv_omega {Δ p} (h : CcttS.HasTypeCS Δ p (.ElU .uOmega)) :
    CcttS.HasTypeCS Δ p .omega :=
  .conv h .elU_uOmega

private theorem elU_conv_el {Δ p t}
    (ht : CcttS.HasTypeCS Δ t (.ElU (.uEl p))) :
    CcttS.HasTypeCS Δ t (CcttS.El p) :=
  .conv ht .elU_uEl

private theorem elU_of_el {Δ p t}
    (ht : CcttS.HasTypeCS Δ t (CcttS.El p)) :
    CcttS.HasTypeCS Δ t (.ElU (.uEl p)) :=
  .conv ht (.symm .elU_uEl)

/-! ### Theorem 2: Forward Soundness of `CicS` into `CcttS` -/

mutual
  /-- **Theorem 2a (Forward Typing Soundness on Stratum S):**
      Every `CicS` typing derivation translates to a well-typed `CcttS` derivation
      in the coded iterative-set universe `U` with `Ω`/`El`, 0-truncated HIT quotients,
      accessibility, and `eps`. -/
  theorem fwdS_sound {Γ t A} (h : CicS.HasTypeS Γ t A) :
      CcttS.HasTypeCS (fwdSCtx Γ) (fwdS t) (.ElU (fwdS A)) := by
    match h with
    | .var hx => exact .var (lookup_fwdSCtx hx)
    | .type => exact .conv .uType (.symm .elU_uType)
    | .prop => exact .conv .uOmega (.symm .elU_uType)
    | .pTrue => exact .conv .otrue (.symm .elU_uOmega)
    | .pFalse => exact .conv .ofalse (.symm .elU_uOmega)
    | .pForall hA hP =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hPO := elU_conv_omega (fwdS_sound hP)
      have hElP : CcttS.HasTypeCS (.ElU (fwdS _) :: fwdSCtx Γ) (CcttS.El (fwdS _)) (.type 0) :=
        .rec1 (.pi (.path .omega hPO .ofalse) .empty)
      exact .conv (.squash (.pi (.ElU hAU) hElP)) (.symm .elU_uOmega)
    | .prf hp =>
      exact .conv (.uEl (elU_conv_omega (fwdS_sound hp))) (.symm .elU_uType)
    | .prfTrue =>
      exact .conv .elTrue (.symm .elU_uEl)
    | .prfFalseElim hC hh =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hhE := elU_conv_el (fwdS_sound hh)
      exact .elFalseElim (.ElU hCU) hhE
    | .pForallLam hA hP hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hPO := elU_conv_omega (fwdS_sound hP)
      have hbE := elU_conv_el (fwdS_sound hb)
      have hElP : CcttS.HasTypeCS (.ElU (fwdS _) :: fwdSCtx Γ) (CcttS.El (fwdS _)) (.type 0) :=
        .rec1 (.pi (.path .omega hPO .ofalse) .empty)
      have hPi : CcttS.HasTypeCS (fwdSCtx Γ) (.pi (.ElU (fwdS _)) (CcttS.El (fwdS _))) (.type _) :=
        .pi (.ElU hAU) hElP
      exact elU_of_el (.squashIn hPi (.lam (.ElU hAU) hbE))
    | .pForallApp hA hP hf ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hPO := elU_conv_omega (fwdS_sound hP)
      have hElP : CcttS.HasTypeCS (.ElU (fwdS _) :: fwdSCtx Γ) (CcttS.El (fwdS _)) (.type 0) :=
        .rec1 (.pi (.path .omega hPO .ofalse) .empty)
      have hPi : CcttS.HasTypeCS (fwdSCtx Γ) (.pi (.ElU (fwdS _)) (CcttS.El (fwdS _))) (.type _) :=
        .pi (.ElU hAU) hElP
      have hfE := elU_conv_el (fwdS_sound hf)
      have hPiProp := CcttS.HasTypeCS.piEl_isProp (.ElU hAU) hPO
      have hout := CcttS.HasTypeCS.squashOut hPi hPiProp hfE
      have happ := CcttS.HasTypeCS.app hout (fwdS_sound ha)
      exact elU_of_el (by rw [fwdS_subst0]; exact happ)
    | .propext (P := P) (Q := Q) (hPQ := hPQ) (hQP := hQP) hP hQ hPQ' hQP' =>
      have hPO := elU_conv_omega (fwdS_sound hP)
      have hQO := elU_conv_omega (fwdS_sound hQ)
      have h1 : CcttS.HasTypeCS (fwdSCtx Γ) (fwdS hPQ) (.ElU (CcttS.uArrow (.uEl (fwdS P)) (.uEl (fwdS Q)))) := by
        have htmp := fwdS_sound hPQ'; rw [fwdS_arrow] at htmp; exact htmp
      have h2 : CcttS.HasTypeCS (fwdSCtx Γ) (fwdS hQP) (.ElU (CcttS.uArrow (.uEl (fwdS Q)) (.uEl (fwdS P)))) := by
        have htmp := fwdS_sound hQP'; rw [fwdS_arrow] at htmp; exact htmp
      have hPathElU : CcttS.ConvCS (fwdSCtx Γ)
          (.path .omega (fwdS P) (fwdS Q))
          (.path (.ElU .uOmega) (fwdS P) (fwdS Q)) (.type 0) :=
        .cong_path (.symm .elU_uOmega) (.refl hPO) (.refl hQO)
      have hB := CcttS.HasTypeCS.boolExt hPO hQO h1 h2
      have hB' : CcttS.HasTypeCS (fwdSCtx Γ) (.boolExt (fwdS P) (fwdS Q) (fwdS hPQ) (fwdS hQP))
          (.path (.ElU .uOmega) (fwdS P) (fwdS Q)) := .conv hB hPathElU
      have hPathU : CcttS.HasTypeCS (fwdSCtx Γ) (.path (.ElU .uOmega) (fwdS P) (fwdS Q)) (.type 0) :=
        .path (.ElU .uOmega) (.conv hPO (.symm .elU_uOmega)) (.conv hQO (.symm .elU_uOmega))
      exact elU_of_el (.squashIn hPathU hB')
    | .empty => exact .conv .uEmpty (.symm .elU_uType)
    | .emptyRec hC he =>
      exact .emptyRec (.ElU (elU_conv_type (fwdS_sound hC))) (.conv (fwdS_sound he) .elU_uEmpty)
    | .empty1 => exact .conv .uEmpty1 (.symm .elU_uType)
    | .empty1Rec hC he =>
      exact .uEmpty1Rec (.ElU (elU_conv_type (fwdS_sound hC))) (fwdS_sound he)
    | .empty2 => exact .conv .uEmpty2 (.symm .elU_uType)
    | .empty2Rec hC he =>
      exact .uEmpty2Rec (.ElU (elU_conv_type (fwdS_sound hC))) (fwdS_sound he)
    | .unit => exact .conv .uUnit (.symm .elU_uType)
    | .unitTT => exact .conv .unitTT (.symm .elU_uUnit)
    | .bool => exact .conv .uBool (.symm .elU_uType)
    | .btrue => exact .conv .btrue (.symm .elU_uBool)
    | .bfalse => exact .conv .bfalse (.symm .elU_uBool)
    | .boolRec hC ht hf hb =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hCbool : CcttS.HasTypeCS (.bool :: fwdSCtx Γ) (.ElU (fwdS _)) (.type _) :=
        .ctxConv .elU_uBool (.ElU hCU)
      have ht' := fwdS_sound ht; rw [fwdS_subst0] at ht'
      have hf' := fwdS_sound hf; rw [fwdS_subst0] at hf'
      have hres := CcttS.HasTypeCS.boolRec hCbool ht' hf' (.conv (fwdS_sound hb) .elU_uBool)
      rw [fwdS_subst0]; exact hres
    | .nat => exact .conv .uNat (.symm .elU_uType)
    | .nzero => exact .conv .nzero (.symm .elU_uNat)
    | .nsucc hn => exact .conv (.nsucc (.conv (fwdS_sound hn) .elU_uNat)) (.symm .elU_uNat)
    | .natRec hC hz hs hn =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hz' := fwdS_sound hz; rw [fwdS_subst0] at hz'
      have hs' := fwdS_sound hs; dsimp only [fwdS] at hs'; rw [fwdS_natStepTarget] at hs'
      have hres := CcttS.HasTypeCS.natRec hCU hz' hs' (.conv (fwdS_sound hn) .elU_uNat)
      rw [fwdS_subst0]; exact hres
    | .pi hA hB =>
      exact .conv (.uPi (elU_conv_type (fwdS_sound hA)) (elU_conv_type (fwdS_sound hB)))
        (.symm .elU_uType)
    | .lam hA hB hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      exact .conv (.lam (.ElU hAU) (fwdS_sound hb)) (.symm (.elU_uPi hAU hBU))
    | .app hA hB hf ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hfPi : CcttS.HasTypeCS (fwdSCtx Γ) (fwdS _) (.pi (.ElU (fwdS _)) (.ElU (fwdS _))) :=
        .conv (fwdS_sound hf) (.elU_uPi hAU hBU)
      have hres := CcttS.HasTypeCS.app hfPi (fwdS_sound ha)
      rw [fwdS_subst0]; exact hres
    | .sigma hA hB =>
      exact .conv (.uSigma (elU_conv_type (fwdS_sound hA)) (elU_conv_type (fwdS_sound hB)))
        (.symm .elU_uType)
    | .pair hA hB ha hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hb' := fwdS_sound hb; rw [fwdS_subst0] at hb'
      exact .conv (.pair (.ElU hAU) (.ElU hBU) (fwdS_sound ha) hb')
        (.symm (.elU_uSigma hAU hBU))
    | .fst hA hB hp =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      exact .fst (.conv (fwdS_sound hp) (.elU_uSigma hAU hBU))
    | .snd hA hB hp =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hres := CcttS.HasTypeCS.snd (.conv (fwdS_sound hp) (.elU_uSigma hAU hBU))
      rw [fwdS_subst0]; exact hres
    | .rec1 hA =>
      exact .conv (.uRec1 (elU_conv_type (fwdS_sound hA))) (.symm .elU_uType)
    | .mkRec1 hA ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      exact .conv (.mkRec1 (fwdS_sound ha)) (.symm (.elU_uRec1 hAU))
    | .proj1 hA hr =>
      have hAU := elU_conv_type (fwdS_sound hA)
      exact .proj1 (.conv (fwdS_sound hr) (.elU_uRec1 hAU))
    | .eq hA ha hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      exact .conv (.squash (.path (.ElU hAU) (fwdS_sound ha) (fwdS_sound hb))) (.symm .elU_uOmega)
    | .refl hA ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have ha' := fwdS_sound ha
      have hPath : CcttS.HasTypeCS (fwdSCtx Γ) (.path (.ElU (fwdS _)) (fwdS _) (fwdS _)) (.type _) :=
        .path (.ElU hAU) ha' ha'
      exact elU_of_el (.squashIn hPath (.refl (.ElU hAU) ha'))
    | .eqRec hA hP ha hb hq hu =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hPU := elU_conv_type (fwdS_sound hP)
      have ha' := fwdS_sound ha
      have hb' := fwdS_sound hb
      have hPath : CcttS.HasTypeCS (fwdSCtx Γ) (.path (.ElU (fwdS _)) (fwdS _) (fwdS _)) (.type _) :=
        .path (.ElU hAU) ha' hb'
      have hqE := elU_conv_el (fwdS_sound hq)
      have hPathProp := CcttS.HasTypeCS.uPath_isProp hAU ha' hb'
      have hqP := CcttS.HasTypeCS.squashOut hPath hPathProp hqE
      have hu' := fwdS_sound hu; rw [fwdS_subst0] at hu'
      have hres := CcttS.HasTypeCS.transport (.ElU hAU) (.ElU hPU) ha' hb' hqP hu'
      rw [fwdS_subst0]; exact hres
    | .quot hA hR =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      exact .conv (.uQuot hAU hR') (.symm .elU_uType)
    | .quotMk hA hR ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      exact .qMk hAU hR' (fwdS_sound ha)
    | .quotLift hA hR hB hf hresp hq =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      have hf' := fwdS_sound hf; rw [fwdS_arrow] at hf'
      have hresp' := fwdS_sound hresp; rw [fwdS_quotRespTy] at hresp'
      exact .qLift hAU hR' hBU hf' hresp' (fwdS_sound hq)
    | .quotSound hA hR ha hb hh =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      have ha' := fwdS_sound ha
      have hb' := fwdS_sound hb
      have hQ : CcttS.HasTypeCS (fwdSCtx Γ) (.uQuot (fwdS _) (fwdS _)) (.U _) := .uQuot hAU hR'
      have hPath : CcttS.HasTypeCS (fwdSCtx Γ)
          (.path (.ElU (.uQuot (fwdS _) (fwdS _))) (.qMk (fwdS _) (fwdS _) (fwdS _)) (.qMk (fwdS _) (fwdS _) (fwdS _)))
          (.type _) :=
        .path (.ElU hQ) (.qMk hAU hR' ha') (.qMk hAU hR' hb')
      exact elU_of_el (.squashIn hPath (.qSound hAU hR' ha' hb' (fwdS_sound hh)))
    | .acc hA hR ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      exact .conv (.acc hAU hR' (fwdS_sound ha)) (.symm .elU_uOmega)
    | .accIntro hA hR ha hf =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      have ha' := fwdS_sound ha
      have hf' := fwdS_sound hf; rw [fwdS_accIntroArgTy] at hf'
      exact elU_of_el (.accIn hAU hR' ha' hf')
    | .accRec hA hR hP ha hh hstep =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
      have hPU := elU_conv_type (fwdS_sound hP)
      have ha' := fwdS_sound ha
      have hhE := elU_conv_el (fwdS_sound hh)
      have hstep' := fwdS_sound hstep; rw [fwdS_accStepTy] at hstep'
      have hres := CcttS.HasTypeCS.accRec hAU hR' hPU ha' hhE hstep'
      rw [fwdS_subst0]; exact hres
    | .nonempty hA =>
      have hAU := elU_conv_type (fwdS_sound hA)
      exact .conv (.squash (.trunc (.ElU hAU))) (.symm .elU_uOmega)
    | .nonemptyIntro hA ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hT : CcttS.HasTypeCS (fwdSCtx Γ) (.trunc (.ElU (fwdS _))) (.type _) := .trunc (.ElU hAU)
      exact elU_of_el (.squashIn hT (.truncIn (.ElU hAU) (fwdS_sound ha)))
    | .choice hA hh =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hT : CcttS.HasTypeCS (fwdSCtx Γ) (.trunc (.ElU (fwdS _))) (.type _) := .trunc (.ElU hAU)
      have hhE := elU_conv_el (fwdS_sound hh)
      exact .eps hAU (.squashOut hT (.truncIsProp (.ElU hAU)) hhE)
    | .conv ht hAB =>
      have hAB' := CcttS.ConvCS.cong_ElU (.conv_ty (fwdS_defConv_sound hAB) .elU_uType)
      exact .conv (fwdS_sound ht) hAB'

  /-- **Theorem 2b (Forward Definitional Conversion Soundness):**
      Every definitional conversion in `CicS.DefConvS` (including `prf_irrel`)
      translates to judgmental conversion `CcttS.ConvCS` with zero path casts. -/
  theorem fwdS_defConv_sound {Γ t u A} (h : CicS.DefConvS Γ t u A) :
      CcttS.ConvCS (fwdSCtx Γ) (fwdS t) (fwdS u) (.ElU (fwdS A)) := by
    match h with
    | .refl ht => exact .refl (fwdS_sound ht)
    | .symm h1 => exact .symm (fwdS_defConv_sound h1)
    | .trans h1 h2 => exact .trans (fwdS_defConv_sound h1) (fwdS_defConv_sound h2)
    | .conv_ty h1 h2 =>
      exact .conv_ty (fwdS_defConv_sound h1)
        (.cong_ElU (.conv_ty (fwdS_defConv_sound h2) .elU_uType))
    | .beta_pi hA hB hb ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hres := CcttS.ConvCS.beta_pi (.ElU hAU) (fwdS_sound hb) (fwdS_sound ha)
      rw [fwdS_subst0, fwdS_subst0]; exact hres
    | .beta_fst hA hB ha hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hb' := fwdS_sound hb; rw [fwdS_subst0] at hb'
      exact .beta_fst (.ElU hAU) (.ElU hBU) (fwdS_sound ha) hb'
    | .beta_snd hA hB ha hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hb' := fwdS_sound hb; rw [fwdS_subst0] at hb'
      have hres := CcttS.ConvCS.beta_snd (.ElU hAU) (.ElU hBU) (fwdS_sound ha) hb'
      rw [fwdS_subst0]; exact hres
    | .beta_proj1 _ ha => exact .beta_proj1 (fwdS_sound ha)
    | .beta_bool_true hC ht hf =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hCbool : CcttS.HasTypeCS (.bool :: fwdSCtx Γ) (.ElU (fwdS _)) (.type _) :=
        .ctxConv .elU_uBool (.ElU hCU)
      have ht' := fwdS_sound ht; rw [fwdS_subst0] at ht'
      have hf' := fwdS_sound hf; rw [fwdS_subst0] at hf'
      have hres := CcttS.ConvCS.beta_bool_true hCbool ht' hf'
      rw [fwdS_subst0]; exact hres
    | .beta_bool_false hC ht hf =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hCbool : CcttS.HasTypeCS (.bool :: fwdSCtx Γ) (.ElU (fwdS _)) (.type _) :=
        .ctxConv .elU_uBool (.ElU hCU)
      have ht' := fwdS_sound ht; rw [fwdS_subst0] at ht'
      have hf' := fwdS_sound hf; rw [fwdS_subst0] at hf'
      have hres := CcttS.ConvCS.beta_bool_false hCbool ht' hf'
      rw [fwdS_subst0]; exact hres
    | .beta_nat_zero hC hz hs =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hz' := fwdS_sound hz; rw [fwdS_subst0] at hz'
      have hs' := fwdS_sound hs; dsimp only [fwdS] at hs'; rw [fwdS_natStepTarget] at hs'
      have hres := CcttS.ConvCS.beta_nat_zero hCU hz' hs'
      rw [fwdS_subst0]; exact hres
    | .beta_nat_succ hC hz hs hn =>
      have hCU := elU_conv_type (fwdS_sound hC)
      have hz' := fwdS_sound hz; rw [fwdS_subst0] at hz'
      have hs' := fwdS_sound hs; dsimp only [fwdS] at hs'; rw [fwdS_natStepTarget] at hs'
      have hres := CcttS.ConvCS.beta_nat_succ hCU hz' hs' (.conv (fwdS_sound hn) .elU_uNat)
      rw [fwdS_subst0]; exact hres
    | .pi_eta hA hB hf =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hfPi : CcttS.HasTypeCS (fwdSCtx Γ) (fwdS _) (.pi (.ElU (fwdS _)) (.ElU (fwdS _))) :=
        .conv (fwdS_sound hf) (.elU_uPi hAU hBU)
      have heta := CcttS.ConvCS.pi_eta (.ElU hAU) hfPi
      dsimp only [fwdS]; rw [fwdS_shift]
      exact .conv_ty heta (.symm (.elU_uPi hAU hBU))
    | .sigma_eta hA hB hp =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hpS : CcttS.HasTypeCS (fwdSCtx Γ) (fwdS _) (.sigma (.ElU (fwdS _)) (.ElU (fwdS _))) :=
        .conv (fwdS_sound hp) (.elU_uSigma hAU hBU)
      exact .conv_ty (.sigma_eta hpS) (.symm (.elU_uSigma hAU hBU))
    | .rec1_eta hA hr =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hrR : CcttS.HasTypeCS (fwdSCtx Γ) (fwdS _) (.rec1 (.ElU (fwdS _))) :=
        .conv (fwdS_sound hr) (.elU_uRec1 hAU)
      exact .conv_ty (.rec1_eta hrR) (.symm (.elU_uRec1 hAU))
    | .prf_irrel hp hu hv =>
      have hpO := elU_conv_omega (fwdS_sound hp)
      have hirrel := CcttS.el_proof_irrel hpO
        (elU_conv_el (fwdS_sound hu))
        (elU_conv_el (fwdS_sound hv))
      exact .conv_ty hirrel (.symm .elU_uEl)
    | .empty_irrel hu hv =>
      exact .conv_ty
        (.empty_eta (.conv (fwdS_sound hu) .elU_uEmpty) (.conv (fwdS_sound hv) .elU_uEmpty))
        (.symm .elU_uEmpty)
    | .cong_pi hA hB =>
      exact .conv_ty
        (.cong_uPi (.conv_ty (fwdS_defConv_sound hA) .elU_uType)
          (.conv_ty (fwdS_defConv_sound hB) .elU_uType))
        (.symm .elU_uType)
    | .cong_sigma hA hB =>
      exact .conv_ty
        (.cong_uSigma (.conv_ty (fwdS_defConv_sound hA) .elU_uType)
          (.conv_ty (fwdS_defConv_sound hB) .elU_uType))
        (.symm .elU_uType)
    | .cong_rec1 hA =>
      exact .conv_ty
        (.cong_uRec1 (.conv_ty (fwdS_defConv_sound hA) .elU_uType))
        (.symm .elU_uType)
    | .cong_prf hp =>
      exact .conv_ty
        (.cong_uEl (.conv_ty (fwdS_defConv_sound hp) .elU_uOmega))
        (.symm .elU_uType)
    | .cong_app hA hB hf ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      have hfPi := CcttS.ConvCS.conv_ty (fwdS_defConv_sound hf) (.elU_uPi hAU hBU)
      have hres := CcttS.ConvCS.cong_app hfPi (fwdS_defConv_sound ha)
      rw [fwdS_subst0]; exact hres
    | .cong_lam hA hB hb =>
      have hAU := elU_conv_type (fwdS_sound hA)
      have hBU := elU_conv_type (fwdS_sound hB)
      exact .conv_ty (.cong_lam (.refl (.ElU hAU)) (fwdS_defConv_sound hb)) (.symm (.elU_uPi hAU hBU))
    | .cong_mkRec1 hA ha =>
      have hAU := elU_conv_type (fwdS_sound hA)
      exact .conv_ty (.cong_mkRec1 (fwdS_defConv_sound ha)) (.symm (.elU_uRec1 hAU))
end

/-- **Theorem 2c (Path-Obligation Soundness):**
    Every `CicS.PathConvS` conversion (including `beta_eq_s`, `beta_quot`, `beta_acc`,
    `quot_sound`, and `prop_ext`) translates to an explicit cubical path derivation in `CcttS`. -/
theorem fwdS_pathConv_sound {Γ t u A} (h : CicS.PathConvS Γ t u A) :
    ∃ p, CcttS.HasTypeCS (fwdSCtx Γ) p (.path (.ElU (fwdS A)) (fwdS t) (fwdS u)) := by
  induction h with
  | ofDef hA ht hdef =>
    have hAU := elU_conv_type (fwdS_sound hA)
    have ht' := fwdS_sound ht
    have hconv := fwdS_defConv_sound hdef
    have hpathConv : CcttS.ConvCS (fwdSCtx Γ)
        (.path (.ElU (fwdS _)) (fwdS _) (fwdS _))
        (.path (.ElU (fwdS _)) (fwdS _) (fwdS _))
        (.type _) :=
      .cong_path (.refl (.ElU hAU)) (.refl ht') hconv
    exact ⟨.refl (.ElU (fwdS _)) (fwdS _), .conv (.refl (.ElU hAU) ht') hpathConv⟩
  | symm hA ht hu _ ih =>
    rcases ih with ⟨p, hp⟩
    have hAU := elU_conv_type (fwdS_sound hA)
    exact ⟨.pathSym (.ElU (fwdS _)) (fwdS _) (fwdS _) p,
      .pathSym (.ElU hAU) (fwdS_sound ht) (fwdS_sound hu) hp⟩
  | trans hA ht hu hv _ _ ih1 ih2 =>
    rcases ih1 with ⟨p, hp⟩
    rcases ih2 with ⟨q, hq⟩
    have hAU := elU_conv_type (fwdS_sound hA)
    exact ⟨.pathTrans (.ElU (fwdS _)) (fwdS _) (fwdS _) (fwdS _) p q,
      .pathTrans (.ElU hAU) (fwdS_sound ht) (fwdS_sound hu) (fwdS_sound hv) hp hq⟩
  | beta_eq_s hA hP ha hu =>
    have hAU := elU_conv_type (fwdS_sound hA)
    have hPU := elU_conv_type (fwdS_sound hP)
    have ha' := fwdS_sound ha
    have hu' := fwdS_sound hu; rw [fwdS_subst0] at hu'
    have hPathProp := CcttS.HasTypeCS.uPath_isProp hAU ha' ha'
    have hbp := CcttS.HasTypeCS.transportBetaPath (.ElU hAU) (.ElU hPU) ha' hPathProp hu'
    rw [fwdS_subst0]
    exact ⟨_, hbp⟩
  | beta_quot hA hR hB hf hresp ha =>
    have hAU := elU_conv_type (fwdS_sound hA)
    have hBU := elU_conv_type (fwdS_sound hB)
    have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
    have hf' := fwdS_sound hf; rw [fwdS_arrow] at hf'
    have hresp' := fwdS_sound hresp; rw [fwdS_quotRespTy] at hresp'
    exact ⟨_, .qBetaPath hAU hR' hBU hf' hresp' (fwdS_sound ha)⟩
  | beta_acc hA hR hP ha hf hstep =>
    have hAU := elU_conv_type (fwdS_sound hA)
    have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
    have hPU := elU_conv_type (fwdS_sound hP)
    have ha' := fwdS_sound ha
    have hf' := fwdS_sound hf; rw [fwdS_accIntroArgTy] at hf'
    have hstep' := fwdS_sound hstep; rw [fwdS_accStepTy] at hstep'
    have hbp := CcttS.HasTypeCS.accBetaPath hAU hR' hPU ha' hf' hstep'
    rw [fwdS_subst0]
    dsimp only [fwdS]
    rw [fwdS_accRecCall]
    exact ⟨_, hbp⟩
  | quot_sound hA hR ha hb hh =>
    have hAU := elU_conv_type (fwdS_sound hA)
    have hR' := fwdS_sound hR; rw [fwdS_relTy] at hR'
    exact ⟨_, .qSound hAU hR' (fwdS_sound ha) (fwdS_sound hb) (fwdS_sound hh)⟩
  | prop_ext hP hQ hPQ hQP =>
    have hPO := elU_conv_omega (fwdS_sound hP)
    have hQO := elU_conv_omega (fwdS_sound hQ)
    have h1 := fwdS_sound hPQ; rw [fwdS_arrow] at h1
    have h2 := fwdS_sound hQP; rw [fwdS_arrow] at h2
    have hB := CcttS.HasTypeCS.boolExt hPO hQO h1 h2
    have hPathElU : CcttS.ConvCS (fwdSCtx Γ)
        (.path .omega (fwdS _) (fwdS _))
        (.path (.ElU .uOmega) (fwdS _) (fwdS _)) (.type 0) :=
      .cong_path (.symm .elU_uOmega) (.refl hPO) (.refl hQO)
    exact ⟨_, .conv hB hPathElU⟩

/-- **Theorem 2d (Cast-Inserted Forward Soundness):**
    Every `CicS.HasTypeCastS` derivation (with arbitrary `PathConvS` type-cast
    obligations from `Eq.rec`, `Quot.lift`, `Acc.rec`, `Quot.sound`, `propext`)
    translates to a well-typed `CcttS` derivation via explicit `coeU` transport casts. -/
theorem fwdS_cast_sound {Γ t A} (h : CicS.HasTypeCastS Γ t A) :
    ∃ e, CcttS.HasTypeCS (fwdSCtx Γ) e (.ElU (fwdS A)) := by
  induction h with
  | ofBase ht => exact ⟨fwdS _, fwdS_sound ht⟩
  | castConv _ hA hB hpath ih =>
    rcases ih with ⟨e, he⟩
    rcases fwdS_pathConv_sound hpath with ⟨p, hp⟩
    have hA' := fwdS_sound hA
    have hB' := fwdS_sound hB
    have hAU := elU_conv_type hA'
    have hBU := elU_conv_type hB'
    have hpU : CcttS.HasTypeCS (fwdSCtx _) p (.path (.U _) (fwdS _) (fwdS _)) :=
      .conv hp (.cong_path .elU_uType (.refl hA') (.refl hB'))
    exact ⟨.coeU (fwdS _) (fwdS _) p e, .coeU hAU hBU hpU he⟩

end TransS
end CicCubical
