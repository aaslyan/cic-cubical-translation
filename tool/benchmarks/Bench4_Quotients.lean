/-!
# Benchmark 4: Quotient Constructions (`ℤ` as `(ℕ × ℕ) / ~`, `ℤ/2ℤ`) — Stratum S

Self-contained Stratum S quotient constructions (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `Quot.sound`):
- `DiffZ := Quot diffRel` for `ℤ = (ℕ × ℕ) / ~` with `zZero`, `zNeg`, `zNeg_zNeg`, `zAdd`, `zAdd_comm`, `zAdd_neg`,
- `Mod2 := Quot mod2Rel` for `ℤ/2ℤ` (via `parity : PNat → Bool`) with `m2Zero`, `m2Add`, `m2Add_comm`, `m2Add_self`.

Uses `Quot.sound` (Stratum S; explicitly flagged by `lean2antt_strat.py`, ZERO `eps`, ZERO `ac`, ZERO `Coded`).
-/

namespace Bench4_Quotients

inductive PNat : Type where
  | zero : PNat
  | succ : PNat → PNat

def padd : PNat → PNat → PNat
  | n, PNat.zero => n
  | n, PNat.succ m => PNat.succ (padd n m)

theorem zero_padd : (n : PNat) → padd PNat.zero n = n
  | PNat.zero => rfl
  | PNat.succ m => congrArg PNat.succ (zero_padd m)

theorem succ_padd (n : PNat) : (m : PNat) → padd (PNat.succ n) m = PNat.succ (padd n m)
  | PNat.zero => rfl
  | PNat.succ k => congrArg PNat.succ (succ_padd n k)

theorem padd_assoc (a b : PNat) : (c : PNat) → padd (padd a b) c = padd a (padd b c)
  | PNat.zero => rfl
  | PNat.succ k => congrArg PNat.succ (padd_assoc a b k)

theorem padd_comm (a : PNat) : (b : PNat) → padd a b = padd b a
  | PNat.zero => (zero_padd a).symm
  | PNat.succ k => Eq.trans (congrArg PNat.succ (padd_comm a k)) (succ_padd k a).symm

theorem padd_swap (a b c d : PNat) :
    padd (padd a b) (padd c d) = padd (padd a c) (padd b d) :=
  Eq.trans (padd_assoc a b (padd c d))
    (Eq.trans
      (congrArg (padd a)
        (Eq.trans (padd_assoc b c d).symm
          (Eq.trans (congrArg (fun x => padd x d) (padd_comm b c))
            (padd_assoc c b d))))
      (padd_assoc a c (padd b d)).symm)

inductive NP : Type where
  | mk : PNat → PNat → NP

def npFst : NP → PNat | NP.mk a _ => a
def npSnd : NP → PNat | NP.mk _ b => b

def diffRel (x y : NP) : Prop :=
  padd (npFst x) (npSnd y) = padd (npFst y) (npSnd x)

def DiffZ : Type := Quot diffRel

def zZero : DiffZ := Quot.mk diffRel (NP.mk PNat.zero PNat.zero)

def zNeg : DiffZ → DiffZ :=
  Quot.lift (fun p => Quot.mk diffRel (NP.mk (npSnd p) (npFst p))) (fun a b hab =>
    Quot.sound (show padd (npSnd a) (npFst b) = padd (npSnd b) (npFst a) from
      Eq.trans (padd_comm (npSnd a) (npFst b))
        (Eq.trans hab.symm (padd_comm (npFst a) (npSnd b)))))

theorem zNeg_mk (a b : PNat) :
    zNeg (Quot.mk diffRel (NP.mk a b)) = Quot.mk diffRel (NP.mk b a) :=
  rfl

theorem zNeg_zNeg (z : DiffZ) : zNeg (zNeg z) = z :=
  Quot.ind (β := fun z => zNeg (zNeg z) = z)
    (fun p => match p with | NP.mk _ _ => rfl) z

def zAddAux (p : NP) : DiffZ → DiffZ :=
  Quot.lift (fun q => Quot.mk diffRel (NP.mk (padd (npFst p) (npFst q)) (padd (npSnd p) (npSnd q))))
    (fun q₁ q₂ hq =>
      Quot.sound
        (Eq.trans (padd_swap (npFst p) (npFst q₁) (npSnd p) (npSnd q₂))
          (Eq.trans (congrArg (padd (padd (npFst p) (npSnd p))) hq)
            (padd_swap (npFst p) (npFst q₂) (npSnd p) (npSnd q₁)).symm)))

def zAdd : DiffZ → DiffZ → DiffZ :=
  Quot.lift zAddAux (fun p₁ p₂ hp =>
    funext (fun z => Quot.ind (β := fun z => zAddAux p₁ z = zAddAux p₂ z) (fun q =>
      Quot.sound
        (Eq.trans (padd_swap (npFst p₁) (npFst q) (npSnd p₂) (npSnd q))
          (Eq.trans (congrArg (fun t => padd t (padd (npFst q) (npSnd q))) hp)
            (padd_swap (npFst p₂) (npFst q) (npSnd p₁) (npSnd q)).symm))) z))

theorem zAdd_comm (x y : DiffZ) : zAdd x y = zAdd y x :=
  Quot.ind (β := fun x => zAdd x y = zAdd y x) (fun p =>
    Quot.ind (β := fun y => zAdd (Quot.mk diffRel p) y = zAdd y (Quot.mk diffRel p)) (fun q =>
      Quot.sound
        (Eq.trans (congrArg (fun t => padd t (padd (npSnd q) (npSnd p))) (padd_comm (npFst p) (npFst q)))
          (congrArg (padd (padd (npFst q) (npFst p))) (padd_comm (npSnd q) (npSnd p))))) y) x

theorem zAdd_neg (x : DiffZ) : zAdd x (zNeg x) = zZero :=
  Quot.ind (β := fun x => zAdd x (zNeg x) = zZero) (fun p =>
    Quot.sound
      (show padd (padd (npFst p) (npSnd p)) PNat.zero = padd PNat.zero (padd (npSnd p) (npFst p)) from
        Eq.trans (padd_comm (npFst p) (npSnd p)) (zero_padd (padd (npSnd p) (npFst p))).symm)) x

def bnot : Bool → Bool
  | true => false
  | false => true

def bxor : Bool → Bool → Bool
  | false, b => b
  | true, b => bnot b

theorem bxor_comm : (a b : Bool) → bxor a b = bxor b a
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem bxor_self : (a : Bool) → bxor a a = false
  | false => rfl
  | true => rfl

theorem bxor_false : (a : Bool) → bxor a false = a
  | false => rfl
  | true => rfl

theorem bnot_bxor : (a b : Bool) → bnot (bxor a b) = bxor a (bnot b)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

def parity : PNat → Bool
  | PNat.zero => false
  | PNat.succ n => bnot (parity n)

theorem parity_padd (a : PNat) : (b : PNat) → parity (padd a b) = bxor (parity a) (parity b)
  | PNat.zero => (bxor_false (parity a)).symm
  | PNat.succ k =>
      Eq.trans (congrArg bnot (parity_padd a k)) (bnot_bxor (parity a) (parity k))

def mod2Rel (a b : PNat) : Prop :=
  parity a = parity b

def Mod2 : Type := Quot mod2Rel

def m2Zero : Mod2 := Quot.mk mod2Rel PNat.zero

def m2AddAux (a : PNat) : Mod2 → Mod2 :=
  Quot.lift (fun b => Quot.mk mod2Rel (padd a b)) (fun b₁ b₂ hb =>
    Quot.sound
      (Eq.trans (parity_padd a b₁)
        (Eq.trans (congrArg (bxor (parity a)) hb)
          (parity_padd a b₂).symm)))

def m2Add : Mod2 → Mod2 → Mod2 :=
  Quot.lift m2AddAux (fun a₁ a₂ ha =>
    funext (fun y => Quot.ind (β := fun y => m2AddAux a₁ y = m2AddAux a₂ y) (fun b =>
      Quot.sound
        (Eq.trans (parity_padd a₁ b)
          (Eq.trans (congrArg (fun x => bxor x (parity b)) ha)
            (parity_padd a₂ b).symm))) y))

theorem m2Add_comm (x y : Mod2) : m2Add x y = m2Add y x :=
  Quot.ind (β := fun x => m2Add x y = m2Add y x) (fun a =>
    Quot.ind (β := fun y => m2Add (Quot.mk mod2Rel a) y = m2Add y (Quot.mk mod2Rel a)) (fun b =>
      Quot.sound (congrArg parity (padd_comm a b))) y) x

theorem m2Add_self (x : Mod2) : m2Add x x = m2Zero :=
  Quot.ind (β := fun x => m2Add x x = m2Zero) (fun a =>
    Quot.sound (Eq.trans (parity_padd a a) (bxor_self (parity a)))) x

end Bench4_Quotients
