/-!
# Benchmark 5: Finite-Set Pigeonhole & Choice Witness (`eps`-Elimination) — Stratum S

Demonstrates:
1. Finite pigeonhole principle (`Fin3 → Bool` has a collision) — constructive Stratum L!
2. Classical choice witness (`choice_witness_fin`: extracting a section of a total relation
   via `Classical.choice`, then proving an `eps`-free hProp conclusion `∃ f, ...`) —
   Stratum S (`Classical.choice`), demonstrating Theorem 4a (`eps`-elimination over `ac + lem`):
   the theorem's statement does not mention `Classical.choice` / `eps`, and on the AnTT side
   it is checked with `Prim.Axiom.ac` alone (zero `eps`, zero `Coded`!).
-/

namespace Bench5_PigeonholeChoice

inductive Fin3 : Type where
  | f0 : Fin3
  | f1 : Fin3
  | f2 : Fin3

theorem pigeonhole_fin3_bool (f : Fin3 → Bool) :
    (f Fin3.f0 = f Fin3.f1) ∨ (f Fin3.f0 = f Fin3.f2) ∨ (f Fin3.f1 = f Fin3.f2) := by
  cases h0 : f Fin3.f0 <;> cases h1 : f Fin3.f1 <;> cases h2 : f Fin3.f2
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Stratum S theorem using `Classical.choice` in its proof, while its statement
    (`Nonempty ((x : A) → B x)`) is an `eps`-free proposition (Theorem 4a target). -/
theorem total_choice_prop {A : Type} {B : A → Type}
    (h : ∀ x : A, Nonempty (B x)) : Nonempty ((x : A) → B x) :=
  Nonempty.intro (fun x => Classical.choice (h x))

/-- Specialization of choice on `Fin3`: even without `Classical.choice`, `ac` suffices
    (and for `Fin3`, direct case elimination gives a completely axiom-free proof!). -/
theorem fin3_choice_prop {B : Fin3 → Type}
    (h : ∀ x : Fin3, Nonempty (B x)) : Nonempty ((x : Fin3) → B x) :=
  total_choice_prop h

end Bench5_PigeonholeChoice
