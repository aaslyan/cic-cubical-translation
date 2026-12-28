/-!
# Benchmark 2: Peano & Integer Arithmetic + Structural Induction (Pure Stratum L, 0 Axioms)

Self-contained algebraic `PNat` and signed `SInt` with structural induction proofs.
Pure Stratum L: 0 axioms, 0 `Coded`, 0 `lem`, 0 `ac`, 0 `eps`.
-/

namespace Bench2_PeanoInt

inductive PNat : Type where
  | zero : PNat
  | succ : PNat → PNat

def padd : PNat → PNat → PNat
  | n, PNat.zero => n
  | n, PNat.succ m => PNat.succ (padd n m)

def pmul : PNat → PNat → PNat
  | _, PNat.zero => PNat.zero
  | n, PNat.succ m => padd (pmul n m) n

theorem padd_zero (n : PNat) : padd n PNat.zero = n :=
  rfl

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

theorem zero_pmul : (n : PNat) → pmul PNat.zero n = PNat.zero
  | PNat.zero => rfl
  | PNat.succ m => zero_pmul m

theorem pmul_padd (a b : PNat) : (c : PNat) → pmul a (padd b c) = padd (pmul a b) (pmul a c)
  | PNat.zero => rfl
  | PNat.succ k =>
      Eq.trans (congrArg (fun x => padd x a) (pmul_padd a b k))
        (padd_assoc (pmul a b) (pmul a k) a)

/-- Signed integers represented canonically: `pos n` = `+n`, `negSucc n` = `-(n+1)`. -/
inductive SInt : Type where
  | pos     : PNat → SInt
  | negSucc : PNat → SInt

def sneg : SInt → SInt
  | SInt.pos PNat.zero => SInt.pos PNat.zero
  | SInt.pos (PNat.succ n) => SInt.negSucc n
  | SInt.negSucc n => SInt.pos (PNat.succ n)

theorem sneg_sneg : (z : SInt) → sneg (sneg z) = z
  | SInt.pos PNat.zero => rfl
  | SInt.pos (PNat.succ _) => rfl
  | SInt.negSucc _ => rfl

def sisZero : SInt → Bool
  | SInt.pos PNat.zero => true
  | SInt.pos (PNat.succ _) => false
  | SInt.negSucc _ => false

theorem sisZero_sneg : (z : SInt) → sisZero (sneg z) = sisZero z
  | SInt.pos PNat.zero => rfl
  | SInt.pos (PNat.succ _) => rfl
  | SInt.negSucc _ => rfl

end Bench2_PeanoInt
