/-!
# Benchmark 1: Propositional & First-Order Classical Logic (Stratum L_cl: `lem` only)

Pure propositional and first-order classical theorems:
- Double-negation elimination (`dne`),
- Contrapositive (`contrapositive`),
- Both De Morgan laws (`demorgan_and`, `demorgan_or`),
- Peirce's law (`peirce`),
- Drinker's paradox (`drinker_paradox`).

Uses `Classical.em` only (zero `Coded`, zero `Quot`, zero `eps`/`ac` on arbitrary types).
-/

namespace Bench1_ClassicalLogic

theorem dne (P : Prop) (h : ¬ ¬ P) : P :=
  match Classical.em P with
  | Or.inl hp => hp
  | Or.inr hnp => False.elim (h hnp)

theorem contrapositive (P Q : Prop) (h : ¬ Q → ¬ P) : P → Q :=
  fun hp => dne Q (fun hnq => h hnq hp)

theorem demorgan_or (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ P ∧ ¬ Q :=
  And.intro (fun hp => h (Or.inl hp)) (fun hq => h (Or.inr hq))

theorem demorgan_and (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q :=
  match Classical.em P with
  | Or.inl hp => Or.inr (fun hq => h (And.intro hp hq))
  | Or.inr hnp => Or.inl hnp

theorem peirce (P Q : Prop) (h : (P → Q) → P) : P :=
  match Classical.em P with
  | Or.inl hp => hp
  | Or.inr hnp => h (fun hp => False.elim (hnp hp))

theorem drinker_paradox (D : Type) (d₀ : D) (Drinks : D → Prop) :
    ∃ x : D, Drinks x → ∀ y : D, Drinks y :=
  match Classical.em (∀ y : D, Drinks y) with
  | Or.inl hall => Exists.intro d₀ (fun _ => hall)
  | Or.inr hnot =>
      match Classical.em (∃ x : D, ¬ Drinks x) with
      | Or.inl hex =>
          Exists.elim hex (fun x hnx =>
            Exists.intro x (fun hx => False.elim (hnx hx)))
      | Or.inr hnoex =>
          False.elim (hnot (fun y =>
            dne (Drinks y) (fun hny => hnoex (Exists.intro y hny))))

end Bench1_ClassicalLogic
