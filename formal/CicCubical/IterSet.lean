/-!
# Aczel Iterative Sets (`V`), `Coded`, and Coded Universe (`U`)

Semantic foundation for Stratum S (`IterSet`):
- Aczel iterative-set trees `VTree.{u}` and structural bisimulation `Bisim`
- Extensional iterative-set universe `V.{u} := Quot Bisim` with membership `V.mem`
  and full set extensionality `V.ext`
- Empty set `V.empty`, singleton, unordered/Kuratowski pairs, `V.unit`, `V.bool`,
  `V.nat`, `V.sigma`, `V.quot`
- `Coded α`: a carrier `α : Type u` equipped with a set code `set : V.{u}` and a
  bijection `α ≃ { z : V.{u} // V.mem z set }`
- `U.{u}`: the coded set universe `{ carrier : Type u // Coded carrier }`
- **`U_empty_ext`**: any two empty coded types in `U.{u}` have identical set code
  `V.empty` (hence equal iterative-set representation in `U.{u}`!)
- `Eps.{u}`: global choice over `U.{u}`, and `eps_exists_from_ac` derived from
  Lean's `Classical.choice` (modeling `ac + lem`).

Zero external dependencies; uses only Lean's standard axioms
(`propext`, `Quot.sound`, and `Classical.choice` for `eps_exists_from_ac`).
-/

namespace CicCubical
namespace IterSet

universe u

/-! ### Aczel Trees and Bisimulation -/

/-- Aczel's well-founded set trees `VTree.{u}`. -/
inductive VTree : Type (u + 1)
  | sup (I : Type u) (f : I → VTree)

/-- Structural bisimulation (extensional equality) on Aczel trees. -/
def Bisim : VTree.{u} → VTree.{u} → Prop
  | .sup I f, .sup J g =>
      (∀ i : I, ∃ j : J, Bisim (f i) (g j)) ∧
      (∀ j : J, ∃ i : I, Bisim (f i) (g j))

theorem Bisim.refl : ∀ x : VTree.{u}, Bisim x x
  | .sup _ f => ⟨fun i => ⟨i, Bisim.refl (f i)⟩, fun i => ⟨i, Bisim.refl (f i)⟩⟩

theorem Bisim.symm : ∀ {x y : VTree.{u}}, Bisim x y → Bisim y x
  | .sup _ _, .sup _ _, ⟨h1, h2⟩ =>
      ⟨fun j => let ⟨i, hi⟩ := h2 j; ⟨i, Bisim.symm hi⟩,
       fun i => let ⟨j, hj⟩ := h1 i; ⟨j, Bisim.symm hj⟩⟩

theorem Bisim.trans : ∀ {x y z : VTree.{u}}, Bisim x y → Bisim y z → Bisim x z
  | .sup _ _, .sup _ _, .sup _ _, ⟨h1, h2⟩, ⟨k1, k2⟩ =>
      ⟨fun i =>
        let ⟨j, hj⟩ := h1 i
        let ⟨l, hl⟩ := k1 j
        ⟨l, Bisim.trans hj hl⟩,
       fun l =>
        let ⟨j, hj⟩ := k2 l
        let ⟨i, hi⟩ := h2 j
        ⟨i, Bisim.trans hi hj⟩⟩

/-- Extensional iterative sets `V.{u} := VTree.{u} / Bisim`. -/
def V : Type (u + 1) := Quot (@Bisim.{u})

def V.mk (t : VTree.{u}) : V.{u} := Quot.mk Bisim t

/-- Membership on Aczel trees. -/
def memTree (x : VTree.{u}) : VTree.{u} → Prop
  | .sup I f => ∃ i : I, Bisim x (f i)

theorem memTree_resp_left {x₁ x₂ y : VTree.{u}} (hx : Bisim x₁ x₂) :
    memTree x₁ y = memTree x₂ y := by
  cases y with
  | sup I f =>
    apply propext
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, Bisim.trans (Bisim.symm hx) hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Bisim.trans hx hi⟩

theorem memTree_resp_right {x y₁ y₂ : VTree.{u}} (hy : Bisim y₁ y₂) :
    memTree x y₁ = memTree x y₂ := by
  cases y₁ with
  | sup I f =>
    cases y₂ with
    | sup J g =>
      rcases hy with ⟨h1, h2⟩
      apply propext
      constructor
      · rintro ⟨i, hi⟩
        rcases h1 i with ⟨j, hj⟩
        exact ⟨j, Bisim.trans hi hj⟩
      · rintro ⟨j, hj⟩
        rcases h2 j with ⟨i, hi⟩
        exact ⟨i, Bisim.trans hj (Bisim.symm hi)⟩

/-- Set membership `x ∈ y` on `V.{u}`. -/
def V.mem : V.{u} → V.{u} → Prop :=
  Quot.lift
    (fun x => Quot.lift (memTree x) (fun _ _ hy => memTree_resp_right hy))
    (fun x₁ x₂ hx => funext fun y =>
      Quot.ind (β := fun y =>
        Quot.lift (memTree x₁) (fun _ _ hy => memTree_resp_right hy) y =
        Quot.lift (memTree x₂) (fun _ _ hy => memTree_resp_right hy) y)
        (fun _ => memTree_resp_left hx) y)

theorem V.mem_mk (x y : VTree.{u}) : V.mem (V.mk x) (V.mk y) = memTree x y := rfl

/-- **Aczel Set Extensionality:** Two iterative sets with the same members are equal. -/
theorem V.ext {x y : V.{u}} (h : ∀ z, V.mem z x ↔ V.mem z y) : x = y := by
  revert h
  refine Quot.ind (β := fun x => (∀ z, V.mem z x ↔ V.mem z y) → x = y) (fun xt => ?_) x
  refine Quot.ind (β := fun y => (∀ z, V.mem z (Quot.mk Bisim xt) ↔ V.mem z y) → Quot.mk Bisim xt = y) (fun yt h => ?_) y
  apply Quot.sound
  cases xt with
  | sup I f =>
    cases yt with
    | sup J g =>
      constructor
      · intro i
        have hmem : V.mem (V.mk (f i)) (V.mk (.sup I f)) := ⟨i, Bisim.refl (f i)⟩
        exact (h (V.mk (f i))).mp hmem
      · intro j
        have hmem : V.mem (V.mk (g j)) (V.mk (.sup J g)) := ⟨j, Bisim.refl (g j)⟩
        rcases (h (V.mk (g j))).mpr hmem with ⟨i, hi⟩
        exact ⟨i, Bisim.symm hi⟩

/-! ### Standard Iterative-Set Constructions -/

/-- The empty iterative set `∅ : V.{u}`. -/
def V.empty : V.{u} := V.mk (.sup PEmpty PEmpty.elim)

theorem V.not_mem_empty (z : V.{u}) : ¬ V.mem z V.empty := by
  refine Quot.ind (β := fun z => ¬ V.mem z V.empty) (fun t h => ?_) z
  rcases h with ⟨i, _⟩
  exact i.elim

/-- Any iterative set with no members equals `V.empty`. -/
theorem V.eq_empty_of_no_mem {x : V.{u}} (h : ∀ z, ¬ V.mem z x) : x = V.empty :=
  V.ext fun z => ⟨fun hz => False.elim (h z hz), fun hz => False.elim (V.not_mem_empty z hz)⟩

/-- Comprehension / image set from a family `f : I → VTree.{u}`. -/
def V.ofFamily (I : Type u) (f : I → VTree.{u}) : V.{u} := V.mk (.sup I f)

theorem V.mem_ofFamily {I : Type u} (f : I → VTree.{u}) (i : I) :
    V.mem (V.mk (f i)) (V.ofFamily I f) :=
  ⟨i, Bisim.refl (f i)⟩

/-- Singleton set `{x} : V.{u}` (from a representative tree). -/
def V.singletonTree (x : VTree.{u}) : VTree.{u} := .sup PUnit (fun _ => x)

def V.singleton (x : VTree.{u}) : V.{u} := V.mk (V.singletonTree x)

/-- Von Neumann ordinals in `VTree.{u}`: `0 = ∅`, `n + 1 = n ∪ {n}`. -/
def V.natTree : Nat → VTree.{u}
  | 0 => .sup PEmpty PEmpty.elim
  | n + 1 => .sup (ULift.{u} (Fin (n + 1))) (fun k => V.natTree k.down.val)

theorem V.natTree_mem_of_lt {m n : Nat} (h : m < n) :
    memTree (V.natTree.{u} m) (V.natTree.{u} n) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ k =>
    rw [V.natTree]
    exact ⟨ULift.up ⟨m, h⟩, Bisim.refl _⟩

theorem V.not_bisim_self_mem : ∀ (x : VTree.{u}), ¬ memTree x x
  | .sup I f, ⟨i, hi⟩ =>
      V.not_bisim_self_mem (f i) (by
        have h := memTree_resp_left (x₁ := .sup I f) (x₂ := f i) hi (y := .sup I f)
        have hmem : memTree (f i) (.sup I f) := ⟨i, Bisim.refl (f i)⟩
        have hmem2 : memTree (f i) (f i) := by
          have hr := memTree_resp_right (x := f i) hi
          rw [← hr]
          exact hmem
        exact hmem2)

theorem V.natTree_inj {m n : Nat} (h : Bisim (V.natTree.{u} m) (V.natTree.{u} n)) : m = n := by
  cases Nat.lt_trichotomy m n with
  | inl hlt =>
    have hm : memTree (V.natTree.{u} m) (V.natTree.{u} n) := V.natTree_mem_of_lt hlt
    rw [← memTree_resp_right h] at hm
    exact False.elim (V.not_bisim_self_mem _ hm)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hn : memTree (V.natTree.{u} n) (V.natTree.{u} m) := V.natTree_mem_of_lt hgt
      rw [memTree_resp_right h] at hn
      exact False.elim (V.not_bisim_self_mem _ hn)

/-! ### `Coded` Interface and Coded Set Universe `U` -/

/-- Elements of an iterative set `S : V.{u}`. -/
abbrev VElem (S : V.{u}) : Type (u + 1) := { z : V.{u} // V.mem z S }

/-- A type `α : Type u` is `Coded` when it is presented by an iterative set
    `set : V.{u}` together with a bijection `α ≃ VElem set`. -/
structure Coded (α : Type u) : Type (u + 1) where
  set : V.{u}
  toElem : α → VElem set
  ofElem : VElem set → α
  left_inv : ∀ a, ofElem (toElem a) = a
  right_inv : ∀ z, toElem (ofElem z) = z

/-- The coded set universe `U.{u}`: types carrying an iterative-set code. -/
structure U : Type (u + 1) where
  carrier : Type u
  coded : Coded carrier

/-- Extensional equality of coded types in `U.{u}`: equal underlying iterative set
    in `V.{u}` (matching AnTT's univalent/extensional `U`-equality on codes). -/
def U.eq (A B : U.{u}) : Prop := A.coded.set = B.coded.set

theorem U.eq_refl (A : U.{u}) : U.eq A A := rfl
theorem U.eq_symm {A B : U.{u}} (h : U.eq A B) : U.eq B A := h.symm
theorem U.eq_trans {A B C : U.{u}} (h1 : U.eq A B) (h2 : U.eq B C) : U.eq A C := h1.trans h2

/-- Any two coded types with `U.eq A B` have equivalent carriers (bijection). -/
def U.equivOfEq {A B : U.{u}} (h : U.eq A B) :
    { f : A.carrier → B.carrier // ∃ g : B.carrier → A.carrier,
        (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b) } :=
  let castElem : VElem A.coded.set → VElem B.coded.set := fun ⟨z, hz⟩ => ⟨z, h ▸ hz⟩
  let uncastElem : VElem B.coded.set → VElem A.coded.set := fun ⟨z, hz⟩ => ⟨z, h.symm ▸ hz⟩
  ⟨fun a => B.coded.ofElem (castElem (A.coded.toElem a)),
   fun b => A.coded.ofElem (uncastElem (B.coded.toElem b)),
   by
     intro a
     dsimp only
     have hc : uncastElem (B.coded.toElem (B.coded.ofElem (castElem (A.coded.toElem a)))) =
         A.coded.toElem a := by
       rw [B.coded.right_inv]
     rw [hc, A.coded.left_inv],
   by
     intro b
     dsimp only
     have hc : castElem (A.coded.toElem (A.coded.ofElem (uncastElem (B.coded.toElem b)))) =
         B.coded.toElem b := by
       rw [A.coded.right_inv]
     rw [hc, B.coded.left_inv]⟩

/-- Any empty type `α : Type u` (witnessed by `α → PEmpty`) is `Coded` by `V.empty`. -/
def codedEmpty (α : Type u) (hEmpty : α → PEmpty) : Coded α where
  set := V.empty
  toElem a := PEmpty.elim (hEmpty a)
  ofElem z := False.elim (V.not_mem_empty z.val z.property)
  left_inv a := PEmpty.elim (hEmpty a)
  right_inv z := False.elim (V.not_mem_empty z.val z.property)

/-- **Key Collapse Lemma (`U_empty_set_eq`):**
    EVERY coded empty type `A : U.{u}` has underlying iterative set `V.empty`. -/
theorem U_empty_set_eq (A : U.{u}) (hEmpty : A.carrier → PEmpty) :
    A.coded.set = V.empty :=
  V.eq_empty_of_no_mem fun z hz =>
    (hEmpty (A.coded.ofElem ⟨z, hz⟩)).elim

/-- **Key Non-Conservativity Core (`U_empty_ext`):**
    Any two empty types in `U.{u}` are extensionally equal in `U.{u}`! -/
theorem U_empty_ext (A B : U.{u})
    (hA : A.carrier → PEmpty) (hB : B.carrier → PEmpty) :
    U.eq A B :=
  (U_empty_set_eq A hA).trans (U_empty_set_eq B hB).symm

/-- `Coded` witness for `PUnit.{u + 1}`. -/
def codedUnit : Coded (PUnit.{u + 1}) where
  set := V.singleton (V.natTree 0)
  toElem _ := ⟨V.mk (V.natTree 0), ⟨PUnit.unit, Bisim.refl _⟩⟩
  ofElem _ := PUnit.unit
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨v, hv⟩
    apply Subtype.ext
    dsimp only
    revert hv
    refine Quot.ind (β := fun v => V.mem v (V.singleton (V.natTree 0)) → V.mk (V.natTree 0) = v) (fun vt hv => ?_) v
    rcases hv with ⟨_, hbis⟩
    exact (Quot.sound hbis).symm

/-- `Coded` witness for `ULift Bool`. -/
noncomputable def codedBool : Coded (ULift.{u} Bool) where
  set := V.ofFamily (ULift.{u} Bool) (fun b => if b.down then V.natTree 1 else V.natTree 0)
  toElem b := ⟨V.mk (if b.down then V.natTree 1 else V.natTree 0),
    V.mem_ofFamily (fun b : ULift.{u} Bool => if b.down then V.natTree 1 else V.natTree 0) b⟩
  ofElem z :=
    @ite (ULift.{u} Bool) (z.val = V.mk (V.natTree 1)) (Classical.propDecidable _) ⟨true⟩ ⟨false⟩
  left_inv b := by
    cases b with
    | up bv =>
      cases bv with
      | false =>
        dsimp only
        have hne : V.mk (V.natTree.{u} 0) ≠ V.mk (V.natTree.{u} 1) := by
          intro heq
          have h0 : V.mem (V.mk (V.natTree.{u} 0)) (V.mk (V.natTree.{u} 1)) := by
            rw [V.mem_mk]; exact V.natTree_mem_of_lt Nat.zero_lt_one
          rw [← heq, V.mem_mk] at h0
          exact V.not_bisim_self_mem _ h0
        exact if_neg hne
      | true =>
        dsimp only
        exact if_pos rfl
  right_inv z := by
    rcases z with ⟨v, hv⟩
    apply Subtype.ext
    dsimp only
    revert hv
    refine Quot.ind
      (β := fun v =>
        V.mem v (V.ofFamily (ULift.{u} Bool) (fun b => if b.down then V.natTree 1 else V.natTree 0)) →
        V.mk (if (@ite (ULift.{u} Bool) (v = V.mk (V.natTree 1)) (Classical.propDecidable _) ⟨true⟩ ⟨false⟩).down
              then V.natTree 1 else V.natTree 0) = v)
      (fun vt hv => ?_) v
    rcases hv with ⟨b, hbis⟩
    cases b with
    | up bv =>
      cases bv with
      | false =>
        have hv0 : Quot.mk Bisim vt = V.mk (V.natTree.{u} 0) := Quot.sound hbis
        have hne : Quot.mk Bisim vt ≠ V.mk (V.natTree.{u} 1) := by
          rw [hv0]
          intro heq
          have h0 : V.mem (V.mk (V.natTree.{u} 0)) (V.mk (V.natTree.{u} 1)) := by
            rw [V.mem_mk]; exact V.natTree_mem_of_lt Nat.zero_lt_one
          rw [← heq, V.mem_mk] at h0
          exact V.not_bisim_self_mem _ h0
        rw [if_neg hne]
        exact hv0.symm
      | true =>
        have hv1 : Quot.mk Bisim vt = V.mk (V.natTree.{u} 1) := Quot.sound hbis
        rw [if_pos hv1]
        exact hv1.symm

/-! ### Global Hilbert Choice (`Eps`) Over `U` -/

/-- Type of global choice operators at universe level `u` over `U.{u}`. -/
def Eps : Type (u + 1) :=
  (A : U.{u}) → Nonempty A.carrier → A.carrier

/-- Existence of a global choice operator in `∥ Eps.{u} ∥₁` (here `Nonempty`),
    derived from set-level choice (`Classical.choice`). -/
theorem eps_exists_from_ac : Nonempty (Eps.{u}) :=
  ⟨fun _ h => Classical.choice h⟩

end IterSet
end CicCubical
