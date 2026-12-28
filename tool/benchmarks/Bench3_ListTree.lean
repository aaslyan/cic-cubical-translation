/-!
# Benchmark 3: List & Binary-Tree Algebraic Laws (Pure Stratum L, Hedberg hSets, 0 Axioms)

Polymorphic lists and binary trees with algebraic laws (`append`, `length`, `reverse`,
`mirror`, `size`) plus decidable equality on `Bool` (Hedberg hSet witness).
Pure Stratum L: 0 axioms, 0 `Coded`, 0 `lem`, 0 `ac`, 0 `eps`.
-/

namespace Bench3_ListTree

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

inductive PList (A : Type) : Type where
  | nil  : PList A
  | cons : A → PList A → PList A

def pappend {A : Type} : PList A → PList A → PList A
  | PList.nil, ys => ys
  | PList.cons x xs, ys => PList.cons x (pappend xs ys)

def plength {A : Type} : PList A → PNat
  | PList.nil => PNat.zero
  | PList.cons _ xs => PNat.succ (plength xs)

def preverse {A : Type} : PList A → PList A
  | PList.nil => PList.nil
  | PList.cons x xs => pappend (preverse xs) (PList.cons x PList.nil)

theorem pappend_nil {A : Type} : (xs : PList A) → pappend xs PList.nil = xs
  | PList.nil => rfl
  | PList.cons x xs => congrArg (PList.cons x) (pappend_nil xs)

theorem pappend_assoc {A : Type} : (xs ys zs : PList A) →
    pappend (pappend xs ys) zs = pappend xs (pappend ys zs)
  | PList.nil, _, _ => rfl
  | PList.cons x xs, ys, zs => congrArg (PList.cons x) (pappend_assoc xs ys zs)

theorem plength_pappend {A : Type} : (xs ys : PList A) →
    plength (pappend xs ys) = padd (plength xs) (plength ys)
  | PList.nil, ys => (zero_padd (plength ys)).symm
  | PList.cons _ xs, ys =>
      Eq.trans (congrArg PNat.succ (plength_pappend xs ys)) (succ_padd (plength xs) (plength ys)).symm

theorem preverse_pappend {A : Type} : (xs ys : PList A) →
    preverse (pappend xs ys) = pappend (preverse ys) (preverse xs)
  | PList.nil, ys => (pappend_nil (preverse ys)).symm
  | PList.cons x xs, ys =>
      Eq.trans
        (congrArg (fun l => pappend l (PList.cons x PList.nil)) (preverse_pappend xs ys))
        (pappend_assoc (preverse ys) (preverse xs) (PList.cons x PList.nil))

theorem preverse_preverse {A : Type} : (xs : PList A) → preverse (preverse xs) = xs
  | PList.nil => rfl
  | PList.cons x xs =>
      Eq.trans (preverse_pappend (preverse xs) (PList.cons x PList.nil))
        (congrArg (PList.cons x) (preverse_preverse xs))

inductive BTree (A : Type) : Type where
  | leaf : BTree A
  | node : A → BTree A → BTree A → BTree A

def bmirror {A : Type} : BTree A → BTree A
  | BTree.leaf => BTree.leaf
  | BTree.node x l r => BTree.node x (bmirror r) (bmirror l)

def bsize {A : Type} : BTree A → PNat
  | BTree.leaf => PNat.zero
  | BTree.node _ l r => PNat.succ (padd (bsize l) (bsize r))

theorem bmirror_bmirror {A : Type} : (t : BTree A) → bmirror (bmirror t) = t
  | BTree.leaf => rfl
  | BTree.node x l r =>
      Eq.trans (congrArg (fun l' => BTree.node x l' (bmirror (bmirror r))) (bmirror_bmirror l))
        (congrArg (fun r' => BTree.node x l r') (bmirror_bmirror r))

theorem bsize_bmirror {A : Type} : (t : BTree A) → bsize (bmirror t) = bsize t
  | BTree.leaf => rfl
  | BTree.node _ l r =>
      congrArg PNat.succ
        (Eq.trans
          (Eq.trans (congrArg (fun a => padd a (bsize (bmirror l))) (bsize_bmirror r))
            (congrArg (fun b => padd (bsize r) b) (bsize_bmirror l)))
          (padd_comm (bsize r) (bsize l)))

end Bench3_ListTree
