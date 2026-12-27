import CicCubical.IterSet
import CicCubical.TransS

/-!
# Non-Conservativity on Type Equality (`NonConservativity`) — Theorem 3a

Proves Theorem 3a: the set-theoretic translation `CicS → CcttS(Coded)` is
**strictly non-conservative** on statements comparing types in `U`.

Specifically, for the two distinct empty `Type 0` inductive types `CicS.Term.empty1`
and `CicS.Term.empty2`:
1. **Provable in `CcttS(Coded)`:**
   - `ccttS_proves_empty1_eq_empty2_path`:
     `CcttS.HasTypeCS [] codedEmptyPath (.path (.U 0) (fwdS .empty1) (fwdS .empty2))`
   - `ccttS_proves_empty1_eq_empty2`:
     `∃ e, CcttS.HasTypeCS [] e (.ElU (fwdS (.prf (.eq (.type 0) .empty1 .empty2))))`
   - Grounded semantically in `IterSet.U_empty_ext` (demonstrated on two distinct
     Lean empty types `Empty1`, `Empty2`).
2. **Independent of `CicS` (explicit small Aczel-set models in `IterSet.V`):**
   We construct a parameterized Aczel iterative-set model `VModel (tagDistinct : Bool)`
   of `CicS` (at universe levels `Prop : Type 0 : Type 1`, i.e., `HasTypeS1`, which
   embeds faithfully into `CicS.HasTypeS` via `HasTypeS1.toCicS`), interpreting every
   `CicS` term into `IterSet.V.{1}` where `Type 0` codes carry a `Bool` tag:
   - `empty1 ↦ (∅, false)`
   - `empty2 ↦ (∅, tagDistinct)`
   Instantiating `tagDistinct = true` proves **`cicS_not_proves_empty1_eq_empty2`**;
   instantiating `tagDistinct = false` proves **`cicS_not_refutes_empty1_eq_empty2`**.
3. **Combined Theorem 3a (`nonConservativity_empty_types`):**
   Packages all three facts into one headline theorem.

Zero external dependencies; uses only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CicCubical
namespace NonConservativity

open IterSet

/-! ## Part 1: Semantic Illustration in `IterSet.U` and Formal Proof in `CcttS` -/

/-- Two distinct empty inductive types in Lean 4's `Type 0`. -/
inductive Empty1 : Type 0
inductive Empty2 : Type 0

def uEmpty1Sem : U.{0} := ⟨Empty1, codedEmpty Empty1 (fun e => (nomatch e : PEmpty.{1}))⟩
def uEmpty2Sem : U.{0} := ⟨Empty2, codedEmpty Empty2 (fun e => (nomatch e : PEmpty.{1}))⟩

/-- In the semantic coded universe `IterSet.U`, `Empty1` and `Empty2` collapse to the
    exact same iterative-set code `V.empty`. -/
theorem iterSet_empty1_eq_empty2 : U.eq uEmpty1Sem uEmpty2Sem :=
  U_empty_ext uEmpty1Sem uEmpty2Sem (fun e => (nomatch e : PEmpty.{1})) (fun e => (nomatch e : PEmpty.{1}))

/-- The `CicS` proposition asserting `Empty1 =_{Type 0} Empty2`. -/
def emptyEqProp : CicS.Term := .eq (.type 0) .empty1 .empty2

/-- `emptyEqProp` is well-typed in `CicS` (empty context). -/
theorem emptyEqProp_typed : CicS.HasTypeS [] emptyEqProp .prop :=
  .eq .type .empty1 .empty2

/-- Explicit `CcttS` proof term witnessing `Path (U 0) uEmpty1 uEmpty2` via `uExt`
    and `vSet_uEmpty1` / `vSet_uEmpty2`. -/
def codedEmptyPath : CcttS.Term :=
  .uExt .uEmpty1 .uEmpty2 (.refl (.V 0) (.vEmpty 0))

/-- **Theorem 3a (Part 1 — Path equality in `U 0`):**
    `CcttS(Coded)` proves `Path (U 0) (fwdS Empty1) (fwdS Empty2)`. -/
theorem ccttS_proves_empty1_eq_empty2_path :
    CcttS.HasTypeCS [] codedEmptyPath
      (.path (.U 0) (TransS.fwdS .empty1) (TransS.fwdS .empty2)) := by
  have hv1 : CcttS.ConvCS [] (.vEmpty 0) (.vSet .uEmpty1) (.V 0) :=
    .symm .vSet_uEmpty1
  have hv2 : CcttS.ConvCS [] (.vEmpty 0) (.vSet .uEmpty2) (.V 0) :=
    .symm .vSet_uEmpty2
  have hpathConv : CcttS.ConvCS []
      (.path (.V 0) (.vEmpty 0) (.vEmpty 0))
      (.path (.V 0) (.vSet .uEmpty1) (.vSet .uEmpty2)) (.type 1) :=
    .cong_path (.refl .V) hv1 hv2
  have hp : CcttS.HasTypeCS [] (.refl (.V 0) (.vEmpty 0))
      (.path (.V 0) (.vSet .uEmpty1) (.vSet .uEmpty2)) :=
    .conv (.refl .V .vEmpty) hpathConv
  exact .uExt .uEmpty1 .uEmpty2 hp

/-- **Theorem 3a (Part 1b — Translated `CicS` proposition provable in `CcttS`):**
    The translated statement `fwdS (prf (Empty1 =_{Type 0} Empty2))` is inhabited in `CcttS`. -/
theorem ccttS_proves_empty1_eq_empty2 :
    ∃ e, CcttS.HasTypeCS [] e (.ElU (TransS.fwdS (.prf emptyEqProp))) := by
  have hpU : CcttS.HasTypeCS [] codedEmptyPath
      (.path (.U 0) .uEmpty1 .uEmpty2) := ccttS_proves_empty1_eq_empty2_path
  have hPathConv : CcttS.ConvCS []
      (.path (.U 0) .uEmpty1 .uEmpty2)
      (.path (.ElU (.uType 0)) .uEmpty1 .uEmpty2) (.type 1) :=
    .cong_path (.symm .elU_uType) (.refl .uEmpty1) (.refl .uEmpty2)
  have hPathTy : CcttS.HasTypeCS []
      (.path (.ElU (.uType 0)) .uEmpty1 .uEmpty2) (.type 1) :=
    .path (.ElU .uType) (.conv .uEmpty1 (.symm .elU_uType)) (.conv .uEmpty2 (.symm .elU_uType))
  have hsq : CcttS.HasTypeCS [] (.squashIn codedEmptyPath)
      (CcttS.El (.squash (.path (.ElU (.uType 0)) .uEmpty1 .uEmpty2))) :=
    .squashIn hPathTy (.conv hpU hPathConv)
  exact ⟨.squashIn codedEmptyPath, .conv hsq (.symm .elU_uEl)⟩

/-! ## Part 2: ZFC / Aczel Iterative-Set Operations on `IterSet.V` -/

section VSetOps

universe u

/-- Lifting an Aczel tree `VTree.{0}` into `VTree.{1}`. -/
def liftTree : VTree.{0} → VTree.{1}
  | .sup I f => .sup (ULift.{1, 0} I) (fun i => liftTree (f i.down))

theorem liftTree_bisim {x y : VTree.{0}} (h : Bisim x y) :
    Bisim (liftTree x) (liftTree y) := by
  cases x with
  | sup I f =>
    cases y with
    | sup J g =>
      rcases h with ⟨h1, h2⟩
      constructor
      · intro i
        rcases h1 i.down with ⟨j, hj⟩
        exact ⟨ULift.up j, liftTree_bisim hj⟩
      · intro j
        rcases h2 j.down with ⟨i, hi⟩
        exact ⟨ULift.up i, liftTree_bisim hi⟩

theorem liftTree_bisim_inv {x y : VTree.{0}} (h : Bisim (liftTree x) (liftTree y)) :
    Bisim x y := by
  cases x with
  | sup I f =>
    cases y with
    | sup J g =>
      rcases h with ⟨h1, h2⟩
      constructor
      · intro i
        rcases h1 (ULift.up i) with ⟨j, hj⟩
        exact ⟨j.down, liftTree_bisim_inv hj⟩
      · intro j
        rcases h2 (ULift.up j) with ⟨i, hi⟩
        exact ⟨i.down, liftTree_bisim_inv hi⟩

/-- Embedding `liftV : V.{0} → V.{1}`. -/
def liftV : V.{0} → V.{1} :=
  Quot.lift (fun t => V.mk (liftTree t)) (fun _ _ h => Quot.sound (liftTree_bisim h))

theorem liftV_mem_iff {x y : V.{0}} :
    V.mem (liftV x) (liftV y) ↔ V.mem x y := by
  refine Quot.ind (β := fun x => V.mem (liftV x) (liftV y) ↔ V.mem x y) (fun xt => ?_) x
  refine Quot.ind (β := fun y => V.mem (liftV (V.mk xt)) (liftV y) ↔ V.mem (V.mk xt) y) (fun yt => ?_) y
  cases yt with
  | sup I f =>
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.down, liftTree_bisim_inv hi⟩
    · rintro ⟨i, hi⟩; exact ⟨ULift.up i, liftTree_bisim hi⟩

theorem liftV_inj {x y : V.{0}} (h : liftV x = liftV y) : x = y := by
  apply V.ext
  intro z
  rw [← liftV_mem_iff, ← liftV_mem_iff, h]

/-- Classical representative of an iterative set `x : V.{u}`. -/
noncomputable def vRep (x : V.{u}) : VTree.{u} := Classical.choose (Quot.exists_rep x)
theorem vRep_eq (x : V.{u}) : V.mk (vRep x) = x := Classical.choose_spec (Quot.exists_rep x)

/-- Unordered pair `{x, y}` in `V.{u}`. -/
noncomputable def vUpair (x y : V.{u}) : V.{u} :=
  V.mk (.sup (ULift.{u} Bool) (fun b => if b.down then vRep x else vRep y))

theorem mem_vUpair {z x y : V.{u}} :
    V.mem z (vUpair x y) ↔ z = x ∨ z = y := by
  refine Quot.ind (β := fun z => V.mem z (vUpair x y) ↔ z = x ∨ z = y) (fun zt => ?_) z
  constructor
  · rintro ⟨b, hb⟩
    cases b with
    | up bv =>
      cases bv with
      | true =>
        left
        have h1 : V.mk zt = V.mk (vRep x) := Quot.sound hb
        rw [vRep_eq] at h1
        exact h1
      | false =>
        right
        have h1 : V.mk zt = V.mk (vRep y) := Quot.sound hb
        rw [vRep_eq] at h1
        exact h1
  · rintro (rfl | rfl)
    · refine ⟨ULift.up true, ?_⟩
      have h : V.mk zt = V.mk (vRep (V.mk zt)) := (vRep_eq _).symm
      exact exact_bisim h
    · refine ⟨ULift.up false, ?_⟩
      have h : V.mk zt = V.mk (vRep (V.mk zt)) := (vRep_eq _).symm
      exact exact_bisim h
where
  exact_bisim {a b : VTree.{u}} (h : V.mk a = V.mk b) : Bisim a b := by
    have hmem : ∀ z, V.mem z (V.mk a) ↔ V.mem z (V.mk b) := fun z => by rw [h]
    cases a with
    | sup I f =>
      cases b with
      | sup J g =>
        constructor
        · intro i
          exact (hmem (V.mk (f i))).mp ⟨i, Bisim.refl (f i)⟩
        · intro j
          rcases (hmem (V.mk (g j))).mpr ⟨j, Bisim.refl (g j)⟩ with ⟨i, hi⟩
          exact ⟨i, Bisim.symm hi⟩

/-- Kuratowski ordered pair `⟨x, y⟩ := {{x}, {x, y}}` in `V.{u}`. -/
noncomputable def kpair (x y : V.{u}) : V.{u} :=
  vUpair (vUpair x x) (vUpair x y)

theorem vUpair_eq_iff {a b c d : V.{u}} :
    vUpair a b = vUpair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := mem_vUpair.mp (h ▸ mem_vUpair.mpr (Or.inl rfl))
    have hb : b = c ∨ b = d := mem_vUpair.mp (h ▸ mem_vUpair.mpr (Or.inr rfl))
    have hc : c = a ∨ c = b := mem_vUpair.mp (h.symm ▸ mem_vUpair.mpr (Or.inl rfl))
    have hd : d = a ∨ d = b := mem_vUpair.mp (h.symm ▸ mem_vUpair.mpr (Or.inr rfl))
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases hc with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply V.ext; intro z; simp only [mem_vUpair]; exact Or.comm

theorem kpair_inj {a b c d : V.{u}} (h : kpair a b = kpair c d) : a = c ∧ b = d := by
  have h1 := vUpair_eq_iff.mp h
  rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩
  · have ha : a = c := by
      rcases vUpair_eq_iff.mp h11 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha
    subst ha
    rcases vUpair_eq_iff.mp h12 with ⟨_, hb⟩ | ⟨hca, hcb⟩
    · exact ⟨rfl, hb⟩
    · exact ⟨rfl, hcb.trans hca⟩
  · have hac : a = c ∧ a = d := by
      rcases vUpair_eq_iff.mp h11 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    rcases hac with ⟨rfl, rfl⟩
    have hba : b = a := by
      rcases vUpair_eq_iff.mp h12 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact h2
    exact ⟨rfl, hba⟩

/-- First and second projections of Kuratowski pairs (via `Classical.choice`). -/
noncomputable def kFst (p : V.{u}) : V.{u} :=
  letI := Classical.propDecidable
  if h : ∃ a b, p = kpair a b then Classical.choose h else V.empty

noncomputable def kSnd (p : V.{u}) : V.{u} :=
  letI := Classical.propDecidable
  if h : ∃ a b, p = kpair a b then Classical.choose (Classical.choose_spec h) else V.empty

theorem kFst_kpair (a b : V.{u}) : kFst (kpair a b) = a := by
  unfold kFst
  have hex : ∃ x y, kpair a b = kpair x y := ⟨a, b, rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  exact (kpair_inj hspec).1.symm

theorem kSnd_kpair (a b : V.{u}) : kSnd (kpair a b) = b := by
  unfold kSnd
  have hex : ∃ x y, kpair a b = kpair x y := ⟨a, b, rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  exact (kpair_inj hspec).2.symm

/-- Set of elements built from a `Type u` family `f : I → V.{u}`. -/
noncomputable def vSetOf (I : Type u) (f : I → V.{u}) : V.{u} :=
  V.mk (.sup I (fun i => vRep (f i)))

theorem mem_vSetOf {I : Type u} {f : I → V.{u}} {z : V.{u}} :
    V.mem z (vSetOf I f) ↔ ∃ i : I, z = f i := by
  refine Quot.ind (β := fun z => V.mem z (vSetOf I f) ↔ ∃ i : I, z = f i) (fun zt => ?_) z
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h1 : V.mk zt = V.mk (vRep (f i)) := Quot.sound hi
    rw [vRep_eq] at h1
    exact h1
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h1 : V.mk zt = V.mk (vRep (f i)) := hi.trans (vRep_eq (f i)).symm
    have hmem : ∀ w, V.mem w (V.mk zt) ↔ V.mem w (V.mk (vRep (f i))) := fun w => by rw [h1]
    cases zt with
    | sup A fa =>
      cases hq : vRep (f i) with
      | sup B fb =>
        rw [hq] at hmem
        change Bisim (.sup A fa) (vRep (f i))
        rw [hq]
        constructor
        · intro a; exact (hmem (V.mk (fa a))).mp ⟨a, Bisim.refl (fa a)⟩
        · intro b
          rcases (hmem (V.mk (fb b))).mpr ⟨b, Bisim.refl (fb b)⟩ with ⟨a, ha⟩
          exact ⟨a, Bisim.symm ha⟩

/-- Separation (subset comprehension) `{ x ∈ S | P x }` in `V.{u}`. -/
noncomputable def vSep (S : V.{u}) (P : V.{u} → Prop) : V.{u} :=
  match vRep S with
  | .sup I f =>
      vSetOf { i : I // P (V.mk (f i)) } (fun i => V.mk (f i.val))

theorem mem_vSep {S : V.{u}} {P : V.{u} → Prop} {z : V.{u}} :
    V.mem z (vSep S P) ↔ V.mem z S ∧ P z := by
  unfold vSep
  have hS : S = V.mk (vRep S) := (vRep_eq S).symm
  cases hq : vRep S with
  | sup I f =>
    rw [hq] at hS
    rw [mem_vSetOf]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      refine ⟨?_, hi⟩
      rw [hS]
      exact ⟨i, Bisim.refl (f i)⟩
    · rintro ⟨hz, hP⟩
      rw [hS] at hz
      have hz' : ∃ i : I, z = V.mk (f i) := by
        revert hz
        refine Quot.ind (β := fun z => V.mem z (V.mk (.sup I f)) → ∃ i : I, z = V.mk (f i)) (fun zt h => ?_) z
        rcases h with ⟨i, hi⟩
        exact ⟨i, Quot.sound hi⟩
      rcases hz' with ⟨i, rfl⟩
      exact ⟨⟨i, hP⟩, rfl⟩

/-- Replacement (image of a set `S` under `g : V.{u} → V.{u}`) in `V.{u}`. -/
noncomputable def vImage (S : V.{u}) (g : V.{u} → V.{u}) : V.{u} :=
  match vRep S with
  | .sup I f => vSetOf I (fun i => g (V.mk (f i)))

theorem mem_vImage {S : V.{u}} {g : V.{u} → V.{u}} {z : V.{u}} :
    V.mem z (vImage S g) ↔ ∃ x, V.mem x S ∧ z = g x := by
  unfold vImage
  have hS : S = V.mk (vRep S) := (vRep_eq S).symm
  cases hq : vRep S with
  | sup I f =>
    rw [hq] at hS
    rw [mem_vSetOf]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨V.mk (f i), hS ▸ ⟨i, Bisim.refl (f i)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hS] at hx
      have hx' : ∃ i : I, x = V.mk (f i) := by
        revert hx
        refine Quot.ind (β := fun x => V.mem x (V.mk (.sup I f)) → ∃ i : I, x = V.mk (f i)) (fun xt h => ?_) x
        rcases h with ⟨i, hi⟩
        exact ⟨i, Quot.sound hi⟩
      rcases hx' with ⟨i, rfl⟩
      exact ⟨i, rfl⟩

/-- Function graph `{(x, g x) | x ∈ S}` in `V.{u}`. -/
noncomputable def vFun (S : V.{u}) (g : V.{u} → V.{u}) : V.{u} :=
  vImage S (fun x => kpair x (g x))

/-- Function application `f(a)` on set-theoretic graphs in `V.{u}`. -/
noncomputable def vApp (f a : V.{u}) : V.{u} :=
  letI := Classical.propDecidable
  if h : ∃ y, V.mem (kpair a y) f then Classical.choose h else V.empty

theorem vApp_vFun {S : V.{u}} {g : V.{u} → V.{u}} {a : V.{u}} (ha : V.mem a S) :
    vApp (vFun S g) a = g a := by
  unfold vApp
  have hex : ∃ y, V.mem (kpair a y) (vFun S g) :=
    ⟨g a, mem_vImage.mpr ⟨a, ha, rfl⟩⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  rcases mem_vImage.mp hspec with ⟨x, _, hpair⟩
  rcases kpair_inj hpair with ⟨rfl, hy⟩
  exact hy

/-- Index type and element map of a `VTree.{u}` (avoids dependent `▸` casts). -/
def vTreeIdx : VTree.{u} → Type u
  | .sup I _ => I

def vTreeElem : ∀ t : VTree.{u}, vTreeIdx t → V.{u}
  | .sup _ f, i => V.mk (f i)

theorem mem_iff_vTreeElem {S : V.{u}} {z : V.{u}} :
    V.mem z S ↔ ∃ i : vTreeIdx (vRep S), z = vTreeElem (vRep S) i := by
  have hS : S = V.mk (vRep S) := (vRep_eq S).symm
  cases hq : vRep S with
  | sup I f =>
    rw [hq] at hS
    rw [hS]
    dsimp only [vTreeIdx, vTreeElem]
    constructor
    · intro hz
      revert hz
      refine Quot.ind (β := fun z => V.mem z (V.mk (.sup I f)) → ∃ i : I, z = V.mk (f i)) (fun zt h => ?_) z
      rcases h with ⟨i, hi⟩; exact ⟨i, Quot.sound hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Bisim.refl (f i)⟩

/-- Dependent function space `Π (x ∈ S), F x` in `V.{u}` (set of all functional graphs). -/
noncomputable def vPi (S : V.{u}) (F : V.{u} → V.{u}) : V.{u} :=
  let I := vTreeIdx (vRep S)
  let elemS : I → V.{u} := vTreeElem (vRep S)
  let idxOf : I → Type u := fun i => vTreeIdx (vRep (F (elemS i)))
  let valOf : ∀ i, idxOf i → V.{u} := fun i j => vTreeElem (vRep (F (elemS i))) j
  let extFn : (∀ i, idxOf i) → Prop := fun h =>
    ∀ i₁ i₂, elemS i₁ = elemS i₂ → valOf i₁ (h i₁) = valOf i₂ (h i₂)
  vSetOf { h : ∀ i, idxOf i // extFn h } (fun h =>
    vSetOf I (fun i => kpair (elemS i) (valOf i (h.val i))))

theorem mem_vPi_iff {S : V.{u}} {F : V.{u} → V.{u}} {fn : V.{u}} :
    V.mem fn (vPi S F) ↔
      (∃ g : V.{u} → V.{u}, (∀ x, V.mem x S → V.mem (g x) (F x)) ∧ fn = vFun S g) := by
  unfold vPi
  dsimp only
  rw [mem_vSetOf]
  constructor
  · rintro ⟨⟨h, hext⟩, rfl⟩
    let G := vSetOf (vTreeIdx (vRep S))
      (fun i => kpair (vTreeElem (vRep S) i) (vTreeElem (vRep (F (vTreeElem (vRep S) i))) (h i)))
    have hApp : ∀ i, vApp G (vTreeElem (vRep S) i) =
        vTreeElem (vRep (F (vTreeElem (vRep S) i))) (h i) := by
      intro i
      unfold vApp
      have hex : ∃ y, V.mem (kpair (vTreeElem (vRep S) i) y) G :=
        ⟨_, mem_vSetOf.mpr ⟨i, rfl⟩⟩
      rw [dif_pos hex]
      rcases mem_vSetOf.mp (Classical.choose_spec hex) with ⟨k, hk⟩
      rcases kpair_inj hk with ⟨hfk, hval⟩
      exact hval.trans (hext k i hfk.symm)
    refine ⟨vApp G, ?_, ?_⟩
    · intro x hx
      rcases mem_iff_vTreeElem.mp hx with ⟨i, rfl⟩
      rw [hApp i]
      exact mem_iff_vTreeElem.mpr ⟨h i, rfl⟩
    · apply V.ext; intro z
      rw [vFun, mem_vSetOf, mem_vImage]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨vTreeElem (vRep S) i, mem_iff_vTreeElem.mpr ⟨i, rfl⟩, by rw [hApp i]⟩
      · rintro ⟨x, hx, rfl⟩
        rcases mem_iff_vTreeElem.mp hx with ⟨i, rfl⟩
        exact ⟨i, by rw [hApp i]⟩
  · rintro ⟨g, hg, rfl⟩
    have hch : ∀ i : vTreeIdx (vRep S),
        ∃ j : vTreeIdx (vRep (F (vTreeElem (vRep S) i))),
          vTreeElem (vRep (F (vTreeElem (vRep S) i))) j = g (vTreeElem (vRep S) i) := by
      intro i
      rcases mem_iff_vTreeElem.mp (hg _ (mem_iff_vTreeElem.mpr ⟨i, rfl⟩)) with ⟨j, hj⟩
      exact ⟨j, hj.symm⟩
    let h : ∀ i, vTreeIdx (vRep (F (vTreeElem (vRep S) i))) := fun i => Classical.choose (hch i)
    have hspec : ∀ i, vTreeElem (vRep (F (vTreeElem (vRep S) i))) (h i) =
        g (vTreeElem (vRep S) i) := fun i => Classical.choose_spec (hch i)
    refine ⟨⟨h, fun i₁ i₂ heq => by rw [hspec i₁, hspec i₂, heq]⟩, ?_⟩
    apply V.ext; intro z
    rw [vFun, mem_vImage, mem_vSetOf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases mem_iff_vTreeElem.mp hx with ⟨i, rfl⟩
      exact ⟨i, by rw [hspec i]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨vTreeElem (vRep S) i, mem_iff_vTreeElem.mpr ⟨i, rfl⟩, by rw [hspec i]⟩

theorem vFun_vApp_eta {S : V.{u}} {F : V.{u} → V.{u}} {fn : V.{u}}
    (h : V.mem fn (vPi S F)) : fn = vFun S (vApp fn) := by
  rcases mem_vPi_iff.mp h with ⟨g, _, rfl⟩
  apply V.ext
  intro z
  change V.mem z (vImage S (fun x => kpair x (g x))) ↔
    V.mem z (vImage S (fun x => kpair x (vApp (vFun S g) x)))
  rw [mem_vImage, mem_vImage]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [vApp_vFun hx]⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [vApp_vFun hx]⟩

/-- Dependent pair space `Σ (x ∈ S), F x` in `V.{u}`. -/
noncomputable def vSigma (S : V.{u}) (F : V.{u} → V.{u}) : V.{u} :=
  let I := vTreeIdx (vRep S)
  let elemS : I → V.{u} := vTreeElem (vRep S)
  vSetOf (Σ i : I, vTreeIdx (vRep (F (elemS i))))
    (fun p => kpair (elemS p.1) (vTreeElem (vRep (F (elemS p.1))) p.2))

theorem mem_vSigma_iff {S : V.{u}} {F : V.{u} → V.{u}} {z : V.{u}} :
    V.mem z (vSigma S F) ↔ ∃ a b, V.mem a S ∧ V.mem b (F a) ∧ z = kpair a b := by
  unfold vSigma
  dsimp only
  rw [mem_vSetOf]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨vTreeElem (vRep S) i, vTreeElem (vRep (F (vTreeElem (vRep S) i))) j,
      mem_iff_vTreeElem.mpr ⟨i, rfl⟩, mem_iff_vTreeElem.mpr ⟨j, rfl⟩, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases mem_iff_vTreeElem.mp ha with ⟨i, rfl⟩
    rcases mem_iff_vTreeElem.mp hb with ⟨j, rfl⟩
    exact ⟨⟨i, j⟩, rfl⟩

theorem vPi_ext {S : V.{u}} {F₁ F₂ : V.{u} → V.{u}}
    (h : ∀ x, V.mem x S → F₁ x = F₂ x) : vPi S F₁ = vPi S F₂ := by
  apply V.ext; intro fn
  rw [mem_vPi_iff, mem_vPi_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, fun x hx => h x hx ▸ hg x hx, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, fun x hx => (h x hx).symm ▸ hg x hx, rfl⟩

theorem vSigma_ext {S : V.{u}} {F₁ F₂ : V.{u} → V.{u}}
    (h : ∀ x, V.mem x S → F₁ x = F₂ x) : vSigma S F₁ = vSigma S F₂ := by
  apply V.ext; intro z
  rw [mem_vSigma_iff, mem_vSigma_iff]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, h a ha ▸ hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, (h a ha).symm ▸ hb, rfl⟩

/-- Standard booleans, naturals, unit, and truth values in `V.{u}`. -/
def v0 : V.{u} := V.mk (V.natTree 0)
def v1 : V.{u} := V.mk (V.natTree 1)
def vNatVal (n : Nat) : V.{u} := V.mk (V.natTree n)

theorem v0_ne_v1 : (v0 : V.{u}) ≠ v1 := by
  intro h
  have hmem : V.mem (v0 : V.{u}) v1 := by
    rw [v0, v1, V.mem_mk]; exact V.natTree_mem_of_lt Nat.zero_lt_one
  rw [← h, v0, V.mem_mk] at hmem
  exact V.not_bisim_self_mem _ hmem

theorem vNatVal_inj {m n : Nat} (h : (vNatVal m : V.{u}) = vNatVal n) : m = n := by
  have hmem : ∀ z, V.mem z (vNatVal m : V.{u}) ↔ V.mem z (vNatVal n) := fun z => by rw [h]
  cases Nat.lt_trichotomy m n with
  | inl hlt =>
    have hm : V.mem (vNatVal m : V.{u}) (vNatVal n) := by
      rw [vNatVal, vNatVal, V.mem_mk]; exact V.natTree_mem_of_lt hlt
    rw [← hmem, vNatVal, V.mem_mk] at hm
    exact False.elim (V.not_bisim_self_mem _ hm)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hn : V.mem (vNatVal n : V.{u}) (vNatVal m) := by
        rw [vNatVal, vNatVal, V.mem_mk]; exact V.natTree_mem_of_lt hgt
      rw [hmem, vNatVal, V.mem_mk] at hn
      exact False.elim (V.not_bisim_self_mem _ hn)

noncomputable def vUnitSet : V.{u} := vUpair v0 v0
noncomputable def vBoolSet : V.{u} := vUpair v0 v1
noncomputable def vPropSet : V.{u} := vUpair v0 v1
noncomputable def vNatSet : V.{u} := vSetOf (ULift.{u} Nat) (fun n => vNatVal n.down)
noncomputable def vPrfSet (p : V.{u}) : V.{u} :=
  letI := Classical.propDecidable
  if p = v1 then vUnitSet else V.empty

theorem mem_vUnitSet {z : V.{u}} : V.mem z vUnitSet ↔ z = v0 := by
  rw [vUnitSet, mem_vUpair]; exact ⟨fun | Or.inl h => h | Or.inr h => h, Or.inl⟩

theorem mem_vBoolSet {z : V.{u}} : V.mem z vBoolSet ↔ z = v0 ∨ z = v1 := mem_vUpair

theorem mem_vNatSet {z : V.{u}} : V.mem z vNatSet ↔ ∃ n : Nat, z = vNatVal n := by
  rw [vNatSet, mem_vSetOf]
  exact ⟨fun ⟨n, hn⟩ => ⟨n.down, hn⟩, fun ⟨n, hn⟩ => ⟨ULift.up n, hn⟩⟩

/-- Reflexive-symmetric-transitive closure of a relation `R` on `S` in `V.{u}`. -/
inductive EqvGen (S : V.{u}) (R : V.{u} → V.{u} → Prop) : V.{u} → V.{u} → Prop
  | rel {a b} : V.mem a S → V.mem b S → R a b → EqvGen S R a b
  | refl {a} : V.mem a S → EqvGen S R a a
  | symm {a b} : EqvGen S R a b → EqvGen S R b a
  | trans {a b c} : EqvGen S R a b → EqvGen S R b c → EqvGen S R a c

noncomputable def vQuotClass (S : V.{u}) (R : V.{u} → V.{u} → Prop) (a : V.{u}) : V.{u} :=
  vSep S (fun x => EqvGen S R a x)

noncomputable def vQuotSet (S : V.{u}) (R : V.{u} → V.{u} → Prop) : V.{u} :=
  vImage S (vQuotClass S R)

theorem vQuotClass_eq {S : V.{u}} {R : V.{u} → V.{u} → Prop} {a b : V.{u}}
    (h : EqvGen S R a b) : vQuotClass S R a = vQuotClass S R b := by
  apply V.ext; intro z
  simp only [vQuotClass, mem_vSep]
  exact ⟨fun ⟨hz, h1⟩ => ⟨hz, .trans (.symm h) h1⟩, fun ⟨hz, h1⟩ => ⟨hz, .trans h h1⟩⟩

theorem vQuotClass_self_mem {S : V.{u}} {R : V.{u} → V.{u} → Prop} {a : V.{u}}
    (ha : V.mem a S) : V.mem a (vQuotClass S R a) :=
  mem_vSep.mpr ⟨ha, .refl ha⟩

theorem vQuotLift_resp {S : V.{u}} {R : V.{u} → V.{u} → Prop} {f : V.{u} → V.{u}}
    (hresp : ∀ x y, V.mem x S → V.mem y S → R x y → f x = f y)
    {a b : V.{u}} (h : EqvGen S R a b) : f a = f b := by
  induction h with
  | rel hx hy hr => exact hresp _ _ hx hy hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end VSetOps

/-! ## Part 3: Parameterized Small Aczel-Set Model of `CicS` (Levels `Prop : Type 0 : Type 1`) -/

/- Level-bounded `CicS` typing judgment (`HasTypeS1`):
    exact restriction of `CicS.HasTypeS` to universe levels `u, v ≤ 1`
    (i.e. `Prop : Type 0 : Type 1`, with `Empty1, Empty2 : Type 0` and
    `Empty1 =_{Type 0} Empty2 : Prop`). Every `HasTypeS1` derivation is a
    genuine `CicS.HasTypeS` derivation (`HasTypeS1.toCicS`). -/
mutual
  inductive HasTypeS1 : CicS.Ctx → CicS.Term → CicS.Term → Prop
    | var {Γ x A} : CicS.lookup Γ x = some A → HasTypeS1 Γ (.var x) A
    | type0 {Γ} : HasTypeS1 Γ (.type 0) (.type 1)
    | prop {Γ} : HasTypeS1 Γ .prop (.type 0)
    | pTrue {Γ} : HasTypeS1 Γ .pTrue .prop
    | pFalse {Γ} : HasTypeS1 Γ .pFalse .prop
    | pForall {Γ A P u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) P .prop →
        HasTypeS1 Γ (.pForall A P) .prop
    | prf {Γ p} : HasTypeS1 Γ p .prop → HasTypeS1 Γ (.prf p) (.type 0)
    | prfTrue {Γ} : HasTypeS1 Γ .prfTrue (.prf .pTrue)
    | prfFalseElim {Γ C h u} : u ≤ 1 → HasTypeS1 Γ C (.type u) → HasTypeS1 Γ h (.prf .pFalse) →
        HasTypeS1 Γ (.prfFalseElim C h) C
    | pForallLam {Γ A b P u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) P .prop →
        HasTypeS1 (A :: Γ) b (.prf P) → HasTypeS1 Γ (.pForallLam A b) (.prf (.pForall A P))
    | pForallApp {Γ A P f a u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) P .prop →
        HasTypeS1 Γ f (.prf (.pForall A P)) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.pForallApp A P f a) (.prf (CicS.subst0 a P))
    | propext {Γ P Q hPQ hQP} :
        HasTypeS1 Γ P .prop → HasTypeS1 Γ Q .prop →
        HasTypeS1 Γ hPQ (CicS.arrow (.prf P) (.prf Q)) →
        HasTypeS1 Γ hQP (CicS.arrow (.prf Q) (.prf P)) →
        HasTypeS1 Γ (.propext P Q hPQ hQP) (.prf (.eq .prop P Q))
    | empty {Γ} : HasTypeS1 Γ .empty (.type 0)
    | emptyRec {Γ C e u} : u ≤ 1 → HasTypeS1 Γ C (.type u) → HasTypeS1 Γ e .empty →
        HasTypeS1 Γ (.emptyRec C e) C
    | empty1 {Γ} : HasTypeS1 Γ .empty1 (.type 0)
    | empty1Rec {Γ C e u} : u ≤ 1 → HasTypeS1 Γ C (.type u) → HasTypeS1 Γ e .empty1 →
        HasTypeS1 Γ (.empty1Rec C e) C
    | empty2 {Γ} : HasTypeS1 Γ .empty2 (.type 0)
    | empty2Rec {Γ C e u} : u ≤ 1 → HasTypeS1 Γ C (.type u) → HasTypeS1 Γ e .empty2 →
        HasTypeS1 Γ (.empty2Rec C e) C
    | unit {Γ} : HasTypeS1 Γ .unit (.type 0)
    | unitTT {Γ} : HasTypeS1 Γ .unitTT .unit
    | bool {Γ} : HasTypeS1 Γ .bool (.type 0)
    | btrue {Γ} : HasTypeS1 Γ .btrue .bool
    | bfalse {Γ} : HasTypeS1 Γ .bfalse .bool
    | boolRec {Γ C t f b v} : v ≤ 1 →
        HasTypeS1 (.bool :: Γ) C (.type v) → HasTypeS1 Γ t (CicS.subst0 .btrue C) →
        HasTypeS1 Γ f (CicS.subst0 .bfalse C) → HasTypeS1 Γ b .bool →
        HasTypeS1 Γ (.boolRec C t f b) (CicS.subst0 b C)
    | nat {Γ} : HasTypeS1 Γ .nat (.type 0)
    | nzero {Γ} : HasTypeS1 Γ .nzero .nat
    | nsucc {Γ n} : HasTypeS1 Γ n .nat → HasTypeS1 Γ (.nsucc n) .nat
    | natRec {Γ C z s n v} : v ≤ 1 →
        HasTypeS1 (.nat :: Γ) C (.type v) → HasTypeS1 Γ z (CicS.subst0 .nzero C) →
        HasTypeS1 Γ s (.pi .nat (.pi C (CicS.natStepTarget C))) → HasTypeS1 Γ n .nat →
        HasTypeS1 Γ (.natRec C z s n) (CicS.subst0 n C)
    | pi {Γ A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ (.pi A B) (.type (max u v))
    | lam {Γ A b B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 (A :: Γ) b B → HasTypeS1 Γ (.lam A b) (.pi A B)
    | app {Γ f a A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ f (.pi A B) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.app f a) (CicS.subst0 a B)
    | sigma {Γ A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ (.sigma A B) (.type (max u v))
    | pair {Γ A B a b u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ a A → HasTypeS1 Γ b (CicS.subst0 a B) →
        HasTypeS1 Γ (.pair a b) (.sigma A B)
    | fst {Γ p A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ p (.sigma A B) → HasTypeS1 Γ (.fst p) A
    | snd {Γ p A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ p (.sigma A B) → HasTypeS1 Γ (.snd p) (CicS.subst0 (.fst p) B)
    | rec1 {Γ A u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ (.rec1 A) (.type u)
    | mkRec1 {Γ a A u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.mkRec1 a) (.rec1 A)
    | proj1 {Γ r A u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ r (.rec1 A) →
        HasTypeS1 Γ (.proj1 r) A
    | eq {Γ A a b u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ a A → HasTypeS1 Γ b A →
        HasTypeS1 Γ (.eq A a b) .prop
    | refl {Γ A a u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.refl A a) (.prf (.eq A a a))
    | eqRec {Γ A P a b q uTerm u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) P (.type v) →
        HasTypeS1 Γ a A → HasTypeS1 Γ b A →
        HasTypeS1 Γ q (.prf (.eq A a b)) → HasTypeS1 Γ uTerm (CicS.subst0 a P) →
        HasTypeS1 Γ (.eqRec A P a b q uTerm) (CicS.subst0 b P)
    | quot {Γ A R u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) →
        HasTypeS1 Γ (.quot A R) (.type u)
    | quotMk {Γ A R a u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.quotMk A R a) (.quot A R)
    | quotLift {Γ A R B f resp q u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) →
        HasTypeS1 Γ B (.type v) → HasTypeS1 Γ f (CicS.arrow A B) →
        HasTypeS1 Γ resp (CicS.quotRespTy A R B f) → HasTypeS1 Γ q (.quot A R) →
        HasTypeS1 Γ (.quotLift A R B f resp q) B
    | quotSound {Γ A R a b h u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) →
        HasTypeS1 Γ a A → HasTypeS1 Γ b A → HasTypeS1 Γ h (.prf (.app (.app R a) b)) →
        HasTypeS1 Γ (.quotSound A R a b h) (.prf (.eq (.quot A R) (.quotMk A R a) (.quotMk A R b)))
    | acc {Γ A R a u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.acc A R a) .prop
    | accIntro {Γ A R a f u} : u ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) → HasTypeS1 Γ a A →
        HasTypeS1 Γ f (CicS.accIntroArgTy A R a) →
        HasTypeS1 Γ (.accIntro A R a f) (.prf (.acc A R a))
    | accRec {Γ A R P a h step u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 Γ R (CicS.relTy A) →
        HasTypeS1 (A :: Γ) P (.type v) → HasTypeS1 Γ a A →
        HasTypeS1 Γ h (.prf (.acc A R a)) → HasTypeS1 Γ step (CicS.accStepTy A R P) →
        HasTypeS1 Γ (.accRec A R P a h step) (CicS.subst0 a P)
    | nonempty {Γ A u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ (.nonempty A) .prop
    | nonemptyIntro {Γ A a u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ a A →
        HasTypeS1 Γ (.nonemptyIntro A a) (.prf (.nonempty A))
    | choice {Γ A h u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ h (.prf (.nonempty A)) →
        HasTypeS1 Γ (.choice A h) A
    | conv {Γ t A B u} : u ≤ 1 → HasTypeS1 Γ t A → DefConvS1 Γ A B (.type u) → HasTypeS1 Γ t B

  inductive DefConvS1 : CicS.Ctx → CicS.Term → CicS.Term → CicS.Term → Prop
    | refl {Γ t A} : HasTypeS1 Γ t A → DefConvS1 Γ t t A
    | symm {Γ t u A} : DefConvS1 Γ t u A → DefConvS1 Γ u t A
    | trans {Γ t u v A} : DefConvS1 Γ t u A → DefConvS1 Γ u v A → DefConvS1 Γ t v A
    | conv_ty {Γ t u A B k} : k ≤ 1 → DefConvS1 Γ t u A → DefConvS1 Γ A B (.type k) →
        DefConvS1 Γ t u B
    | beta_pi {Γ A b B a u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 (A :: Γ) b B → HasTypeS1 Γ a A →
        DefConvS1 Γ (.app (.lam A b) a) (CicS.subst0 a b) (CicS.subst0 a B)
    | beta_fst {Γ A B a b u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ a A → HasTypeS1 Γ b (CicS.subst0 a B) →
        DefConvS1 Γ (.fst (.pair a b)) a A
    | beta_snd {Γ A B a b u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ a A → HasTypeS1 Γ b (CicS.subst0 a B) →
        DefConvS1 Γ (.snd (.pair a b)) b (CicS.subst0 a B)
    | beta_proj1 {Γ a A u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ a A →
        DefConvS1 Γ (.proj1 (.mkRec1 a)) a A
    | beta_bool_true {Γ C t f v} : v ≤ 1 →
        HasTypeS1 (.bool :: Γ) C (.type v) → HasTypeS1 Γ t (CicS.subst0 .btrue C) →
        HasTypeS1 Γ f (CicS.subst0 .bfalse C) →
        DefConvS1 Γ (.boolRec C t f .btrue) t (CicS.subst0 .btrue C)
    | beta_bool_false {Γ C t f v} : v ≤ 1 →
        HasTypeS1 (.bool :: Γ) C (.type v) → HasTypeS1 Γ t (CicS.subst0 .btrue C) →
        HasTypeS1 Γ f (CicS.subst0 .bfalse C) →
        DefConvS1 Γ (.boolRec C t f .bfalse) f (CicS.subst0 .bfalse C)
    | beta_nat_zero {Γ C z s v} : v ≤ 1 →
        HasTypeS1 (.nat :: Γ) C (.type v) → HasTypeS1 Γ z (CicS.subst0 .nzero C) →
        HasTypeS1 Γ s (.pi .nat (.pi C (CicS.natStepTarget C))) →
        DefConvS1 Γ (.natRec C z s .nzero) z (CicS.subst0 .nzero C)
    | beta_nat_succ {Γ C z s n v} : v ≤ 1 →
        HasTypeS1 (.nat :: Γ) C (.type v) → HasTypeS1 Γ z (CicS.subst0 .nzero C) →
        HasTypeS1 Γ s (.pi .nat (.pi C (CicS.natStepTarget C))) → HasTypeS1 Γ n .nat →
        DefConvS1 Γ (.natRec C z s (.nsucc n)) (.app (.app s n) (.natRec C z s n))
          (CicS.subst0 (.nsucc n) C)
    | pi_eta {Γ f A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ f (.pi A B) →
        DefConvS1 Γ f (.lam A (.app (CicS.shift f) (.var 0))) (.pi A B)
    | sigma_eta {Γ p A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        HasTypeS1 Γ p (.sigma A B) →
        DefConvS1 Γ p (.pair (.fst p) (.snd p)) (.sigma A B)
    | rec1_eta {Γ r A u} : u ≤ 1 → HasTypeS1 Γ A (.type u) → HasTypeS1 Γ r (.rec1 A) →
        DefConvS1 Γ r (.mkRec1 (.proj1 r)) (.rec1 A)
    | prf_irrel {Γ p u v} :
        HasTypeS1 Γ p .prop → HasTypeS1 Γ u (.prf p) → HasTypeS1 Γ v (.prf p) →
        DefConvS1 Γ u v (.prf p)
    | empty_irrel {Γ u v} :
        HasTypeS1 Γ u .empty → HasTypeS1 Γ v .empty → DefConvS1 Γ u v .empty
    | cong_pi {Γ A A' B B' u v} : u ≤ 1 → v ≤ 1 →
        DefConvS1 Γ A A' (.type u) → DefConvS1 (A :: Γ) B B' (.type v) →
        DefConvS1 Γ (.pi A B) (.pi A' B') (.type (max u v))
    | cong_sigma {Γ A A' B B' u v} : u ≤ 1 → v ≤ 1 →
        DefConvS1 Γ A A' (.type u) → DefConvS1 (A :: Γ) B B' (.type v) →
        DefConvS1 Γ (.sigma A B) (.sigma A' B') (.type (max u v))
    | cong_rec1 {Γ A A' u} : u ≤ 1 →
        DefConvS1 Γ A A' (.type u) → DefConvS1 Γ (.rec1 A) (.rec1 A') (.type u)
    | cong_prf {Γ p p'} :
        DefConvS1 Γ p p' .prop → DefConvS1 Γ (.prf p) (.prf p') (.type 0)
    | cong_app {Γ f f' a a' A B u v} : u ≤ 1 → v ≤ 1 →
        HasTypeS1 Γ A (.type u) → HasTypeS1 (A :: Γ) B (.type v) →
        DefConvS1 Γ f f' (.pi A B) → DefConvS1 Γ a a' A →
        DefConvS1 Γ (.app f a) (.app f' a') (CicS.subst0 a B)
end

/- Every `HasTypeS1` derivation is a valid `CicS.HasTypeS` derivation. -/
mutual
  theorem HasTypeS1.toCicS {Γ t A} (h : HasTypeS1 Γ t A) : CicS.HasTypeS Γ t A := by
    match h with
    | .var hx => exact .var hx
    | .type0 => exact .type
    | .prop => exact .prop
    | .pTrue => exact .pTrue
    | .pFalse => exact .pFalse
    | .pForall _ hA hP => exact .pForall hA.toCicS hP.toCicS
    | .prf hp => exact .prf hp.toCicS
    | .prfTrue => exact .prfTrue
    | .prfFalseElim _ hC hh => exact .prfFalseElim hC.toCicS hh.toCicS
    | .pForallLam _ hA hP hb => exact .pForallLam hA.toCicS hP.toCicS hb.toCicS
    | .pForallApp _ hA hP hf ha => exact .pForallApp hA.toCicS hP.toCicS hf.toCicS ha.toCicS
    | .propext hP hQ h1 h2 => exact .propext hP.toCicS hQ.toCicS h1.toCicS h2.toCicS
    | .empty => exact .empty
    | .emptyRec _ hC he => exact .emptyRec hC.toCicS he.toCicS
    | .empty1 => exact .empty1
    | .empty1Rec _ hC he => exact .empty1Rec hC.toCicS he.toCicS
    | .empty2 => exact .empty2
    | .empty2Rec _ hC he => exact .empty2Rec hC.toCicS he.toCicS
    | .unit => exact .unit
    | .unitTT => exact .unitTT
    | .bool => exact .bool
    | .btrue => exact .btrue
    | .bfalse => exact .bfalse
    | .boolRec _ hC ht hf hb => exact .boolRec hC.toCicS ht.toCicS hf.toCicS hb.toCicS
    | .nat => exact .nat
    | .nzero => exact .nzero
    | .nsucc hn => exact .nsucc hn.toCicS
    | .natRec _ hC hz hs hn => exact .natRec hC.toCicS hz.toCicS hs.toCicS hn.toCicS
    | .pi _ _ hA hB => exact .pi hA.toCicS hB.toCicS
    | .lam _ _ hA hB hb => exact .lam hA.toCicS hB.toCicS hb.toCicS
    | .app _ _ hA hB hf ha => exact .app hA.toCicS hB.toCicS hf.toCicS ha.toCicS
    | .sigma _ _ hA hB => exact .sigma hA.toCicS hB.toCicS
    | .pair _ _ hA hB ha hb => exact .pair hA.toCicS hB.toCicS ha.toCicS hb.toCicS
    | .fst _ _ hA hB hp => exact .fst hA.toCicS hB.toCicS hp.toCicS
    | .snd _ _ hA hB hp => exact .snd hA.toCicS hB.toCicS hp.toCicS
    | .rec1 _ hA => exact .rec1 hA.toCicS
    | .mkRec1 _ hA ha => exact .mkRec1 hA.toCicS ha.toCicS
    | .proj1 _ hA hr => exact .proj1 hA.toCicS hr.toCicS
    | .eq _ hA ha hb => exact .eq hA.toCicS ha.toCicS hb.toCicS
    | .refl _ hA ha => exact .refl hA.toCicS ha.toCicS
    | .eqRec _ _ hA hP ha hb hq hu =>
      exact .eqRec hA.toCicS hP.toCicS ha.toCicS hb.toCicS hq.toCicS hu.toCicS
    | .quot _ hA hR => exact .quot hA.toCicS hR.toCicS
    | .quotMk _ hA hR ha => exact .quotMk hA.toCicS hR.toCicS ha.toCicS
    | .quotLift _ _ hA hR hB hf hresp hq =>
      exact .quotLift hA.toCicS hR.toCicS hB.toCicS hf.toCicS hresp.toCicS hq.toCicS
    | .quotSound _ hA hR ha hb hh =>
      exact .quotSound hA.toCicS hR.toCicS ha.toCicS hb.toCicS hh.toCicS
    | .acc _ hA hR ha => exact .acc hA.toCicS hR.toCicS ha.toCicS
    | .accIntro _ hA hR ha hf => exact .accIntro hA.toCicS hR.toCicS ha.toCicS hf.toCicS
    | .accRec _ _ hA hR hP ha hh hstep =>
      exact .accRec hA.toCicS hR.toCicS hP.toCicS ha.toCicS hh.toCicS hstep.toCicS
    | .nonempty _ hA => exact .nonempty hA.toCicS
    | .nonemptyIntro _ hA ha => exact .nonemptyIntro hA.toCicS ha.toCicS
    | .choice _ hA hh => exact .choice hA.toCicS hh.toCicS
    | .conv _ ht hAB => exact .conv ht.toCicS hAB.toCicS

  theorem DefConvS1.toCicS {Γ t u A} (h : DefConvS1 Γ t u A) : CicS.DefConvS Γ t u A := by
    match h with
    | .refl ht => exact .refl ht.toCicS
    | .symm h1 => exact .symm h1.toCicS
    | .trans h1 h2 => exact .trans h1.toCicS h2.toCicS
    | .conv_ty _ h1 h2 => exact .conv_ty h1.toCicS h2.toCicS
    | .beta_pi _ _ hA hB hb ha => exact .beta_pi hA.toCicS hB.toCicS hb.toCicS ha.toCicS
    | .beta_fst _ _ hA hB ha hb => exact .beta_fst hA.toCicS hB.toCicS ha.toCicS hb.toCicS
    | .beta_snd _ _ hA hB ha hb => exact .beta_snd hA.toCicS hB.toCicS ha.toCicS hb.toCicS
    | .beta_proj1 _ hA ha => exact .beta_proj1 hA.toCicS ha.toCicS
    | .beta_bool_true _ hC ht hf => exact .beta_bool_true hC.toCicS ht.toCicS hf.toCicS
    | .beta_bool_false _ hC ht hf => exact .beta_bool_false hC.toCicS ht.toCicS hf.toCicS
    | .beta_nat_zero _ hC hz hs => exact .beta_nat_zero hC.toCicS hz.toCicS hs.toCicS
    | .beta_nat_succ _ hC hz hs hn => exact .beta_nat_succ hC.toCicS hz.toCicS hs.toCicS hn.toCicS
    | .pi_eta _ _ hA hB hf => exact .pi_eta hA.toCicS hB.toCicS hf.toCicS
    | .sigma_eta _ _ hA hB hp => exact .sigma_eta hA.toCicS hB.toCicS hp.toCicS
    | .rec1_eta _ hA hr => exact .rec1_eta hA.toCicS hr.toCicS
    | .prf_irrel hp hu hv => exact .prf_irrel hp.toCicS hu.toCicS hv.toCicS
    | .empty_irrel hu hv => exact .empty_irrel hu.toCicS hv.toCicS
    | .cong_pi _ _ hA hB => exact .cong_pi hA.toCicS hB.toCicS
    | .cong_sigma _ _ hA hB => exact .cong_sigma hA.toCicS hB.toCicS
    | .cong_rec1 _ hA => exact .cong_rec1 hA.toCicS
    | .cong_prf hp => exact .cong_prf hp.toCicS
    | .cong_app _ _ hA hB hf ha => exact .cong_app hA.toCicS hB.toCicS hf.toCicS ha.toCicS
end

/-! ### The Parameterized Aczel-Set Interpreter `eval (tagDistinct : Bool)` in `V.{1}` -/

abbrev W := V.{1}

/-- Tagged set representation: every type code in `W` is a pair `⟨carrier, tag⟩`. -/
noncomputable def mkTy (S : W) (tag : Bool) : W :=
  kpair S (if tag then v1 else v0)

/-- Extract the underlying carrier set of a type code. -/
noncomputable def carrierOf (T : W) : W := kFst T

theorem carrierOf_mkTy (S : W) (tag : Bool) : carrierOf (mkTy S tag) = S :=
  kFst_kpair S _

/-- Universe `Type 0` in `W = V.{1}`: all tagged small sets `⟨liftV s, tag⟩` for
    `s : V.{0}` and `tag : Bool`. -/
noncomputable def vType0Carrier : W :=
  vSetOf (V.{0} × Bool) (fun p => mkTy (liftV p.1) p.2)

noncomputable def vType0Code : W := mkTy vType0Carrier false

/-- Membership in `Type 0` means the code is `mkTy (liftV s) tag` for some small `s : V.{0}`. -/
theorem mem_vType0 {T : W} :
    V.mem T vType0Carrier ↔ ∃ (s : V.{0}) (b : Bool), T = mkTy (liftV s) b := by
  rw [vType0Carrier, mem_vSetOf]
  exact ⟨fun ⟨⟨s, b⟩, h⟩ => ⟨s, b, h⟩, fun ⟨s, b, h⟩ => ⟨⟨s, b⟩, h⟩⟩

/-- Smallness predicate: a set `S : W` is `SmallSet S` if `S = liftV s` for some `s : V.{0}`
    (i.e. `mkTy S b ∈ vType0Carrier`). -/
def SmallSet (S : W) : Prop := ∃ s : V.{0}, S = liftV s

theorem smallSet_empty : SmallSet (V.empty : W) :=
  ⟨V.empty, by
    apply V.ext; intro z
    refine ⟨fun hz => False.elim (V.not_mem_empty z hz), fun hz => ?_⟩
    -- `liftV V.empty` has no members either!
    have : ∀ w : V.{1}, ¬ V.mem w (liftV V.empty) := by
      refine Quot.ind (β := fun w => ¬ V.mem w (liftV V.empty)) (fun wt h => ?_)
      rcases h with ⟨i, _⟩
      exact i.down.elim
    exact False.elim (this z hz)⟩

theorem liftV_eq_of_mem_iff {s : V.{0}} {S : W}
    (h : ∀ z, V.mem z S ↔ ∃ x : V.{0}, V.mem x s ∧ z = liftV x) :
    S = liftV s := by
  apply V.ext; intro z
  rw [h]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact liftV_mem_iff.mpr hx
  · intro hz
    have hq : s = V.mk (vRep s) := (vRep_eq s).symm
    cases hqs : vRep s with
    | sup I f =>
      rw [hqs] at hq
      rw [hq] at hz
      have hz' : ∃ i : I, z = liftV (V.mk (f i)) := by
        revert hz
        refine Quot.ind (β := fun z => V.mem z (liftV (V.mk (.sup I f))) → ∃ i : I, z = liftV (V.mk (f i))) (fun zt hz => ?_) z
        rcases hz with ⟨i, hi⟩
        exact ⟨i.down, Quot.sound hi⟩
      rcases hz' with ⟨i, rfl⟩
      exact ⟨V.mk (f i), hq ▸ ⟨i, Bisim.refl (f i)⟩, rfl⟩

/-- Every element of a small set `liftV s` is itself in the image of `liftV`. -/
theorem exists_liftV_of_mem {s : V.{0}} {z : W} (hz : V.mem z (liftV s)) :
    ∃ x : V.{0}, V.mem x s ∧ z = liftV x := by
  have hq : s = V.mk (vRep s) := (vRep_eq s).symm
  cases hqs : vRep s with
  | sup I f =>
    rw [hqs] at hq
    rw [hq] at hz
    have hz' : ∃ i : I, z = liftV (V.mk (f i)) := by
      revert hz
      refine Quot.ind (β := fun z => V.mem z (liftV (V.mk (.sup I f))) → ∃ i : I, z = liftV (V.mk (f i))) (fun zt hz => ?_) z
      rcases hz with ⟨i, hi⟩
      exact ⟨i.down, Quot.sound hi⟩
    rcases hz' with ⟨i, rfl⟩
    exact ⟨V.mk (f i), hq ▸ ⟨i, Bisim.refl (f i)⟩, rfl⟩

theorem liftV_v0 : liftV (v0 : V.{0}) = (v0 : W) := by
  have h0 : (v0 : V.{0}) = V.empty := by
    apply V.ext; intro z
    exact ⟨fun hz => False.elim (by
      revert hz; refine Quot.ind (β := fun z => ¬ V.mem z v0) (fun zt h => ?_) z
      change memTree zt (V.natTree 0) at h; rw [V.natTree] at h
      rcases h with ⟨i, _⟩; exact i.elim),
      fun hz => False.elim (V.not_mem_empty z hz)⟩
  have h1 : (v0 : W) = V.empty := by
    apply V.ext; intro z
    exact ⟨fun hz => False.elim (by
      revert hz; refine Quot.ind (β := fun z => ¬ V.mem z v0) (fun zt h => ?_) z
      change memTree zt (V.natTree 0) at h; rw [V.natTree] at h
      rcases h with ⟨i, _⟩; exact i.elim),
      fun hz => False.elim (V.not_mem_empty z hz)⟩
  rw [h0, h1]
  apply V.ext; intro z
  constructor
  · intro hz; rcases exists_liftV_of_mem hz with ⟨x, hx, _⟩; exact False.elim (V.not_mem_empty x hx)
  · intro hz; exact False.elim (V.not_mem_empty z hz)

theorem liftV_vNatVal (n : Nat) : liftV (vNatVal n : V.{0}) = (vNatVal n : W) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact liftV_v0
    | succ k =>
      apply V.ext; intro z
      constructor
      · intro hz
        rcases exists_liftV_of_mem hz with ⟨x, hx, rfl⟩
        have hx' : ∃ m : Nat, m < k + 1 ∧ x = vNatVal m := by
          revert hx
          refine Quot.ind (β := fun x => V.mem x (vNatVal (k + 1)) → ∃ m, m < k + 1 ∧ x = vNatVal m) (fun xt h => ?_) x
          change memTree xt (V.natTree (k + 1)) at h
          rw [V.natTree] at h
          rcases h with ⟨i, hi⟩
          exact ⟨i.down.val, i.down.isLt, Quot.sound hi⟩
        rcases hx' with ⟨m, hm, rfl⟩
        rw [ih m hm]
        rw [vNatVal, vNatVal, V.mem_mk]
        exact V.natTree_mem_of_lt hm
      · intro hz
        have hz' : ∃ m : Nat, m < k + 1 ∧ z = vNatVal m := by
          revert hz
          refine Quot.ind (β := fun z => V.mem z (vNatVal (k + 1)) → ∃ m, m < k + 1 ∧ z = vNatVal m) (fun zt h => ?_) z
          change memTree zt (V.natTree (k + 1)) at h
          rw [V.natTree] at h
          rcases h with ⟨i, hi⟩
          exact ⟨i.down.val, i.down.isLt, Quot.sound hi⟩
        rcases hz' with ⟨m, hm, rfl⟩
        rw [← ih m hm, liftV_mem_iff, vNatVal, vNatVal, V.mem_mk]
        exact V.natTree_mem_of_lt hm

theorem liftV_vUpair (a b : V.{0}) : liftV (vUpair a b) = vUpair (liftV a) (liftV b) := by
  apply V.ext; intro z
  rw [mem_vUpair]
  constructor
  · intro hz
    rcases exists_liftV_of_mem hz with ⟨x, hx, rfl⟩
    rcases mem_vUpair.mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> rw [liftV_mem_iff, mem_vUpair]
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem liftV_kpair (a b : V.{0}) : liftV (kpair a b) = kpair (liftV a) (liftV b) := by
  simp only [kpair, liftV_vUpair]

theorem smallSet_unit : SmallSet (vUnitSet : W) :=
  ⟨vUnitSet, by rw [vUnitSet, vUnitSet, liftV_vUpair, liftV_v0]⟩

theorem smallSet_bool : SmallSet (vBoolSet : W) :=
  ⟨vBoolSet, by
    have h1 : liftV (v1 : V.{0}) = (v1 : W) := liftV_vNatVal 1
    rw [vBoolSet, vBoolSet, liftV_vUpair, liftV_v0, h1]⟩

theorem smallSet_nat : SmallSet (vNatSet : W) :=
  ⟨vNatSet, by
    apply V.ext; intro z
    rw [mem_vNatSet]
    constructor
    · rintro ⟨n, rfl⟩
      rw [← liftV_vNatVal n, liftV_mem_iff, mem_vNatSet]
      exact ⟨n, rfl⟩
    · intro hz
      rcases exists_liftV_of_mem hz with ⟨x, hx, rfl⟩
      rcases mem_vNatSet.mp hx with ⟨n, rfl⟩
      exact ⟨n, liftV_vNatVal n⟩⟩

theorem smallSet_prf (p : W) : SmallSet (vPrfSet p) := by
  unfold vPrfSet
  split
  · exact smallSet_unit
  · exact smallSet_empty

theorem smallSet_pi {S : W} {F : W → W} (hS : SmallSet S)
    (hF : ∀ x, V.mem x S → SmallSet (F x)) : SmallSet (vPi S F) := by
  rcases hS with ⟨s0, rfl⟩
  let F0 : V.{0} → V.{0} := fun x =>
    letI := Classical.propDecidable
    if h : V.mem x s0 then Classical.choose (hF (liftV x) (liftV_mem_iff.mpr h)) else V.empty
  have hF0 : ∀ x, V.mem x s0 → F (liftV x) = liftV (F0 x) := fun x hx => by
    dsimp only [F0]; rw [dif_pos hx]; exact Classical.choose_spec (hF (liftV x) (liftV_mem_iff.mpr hx))
  refine ⟨vPi s0 F0, ?_⟩
  apply V.ext; intro fn
  rw [mem_vPi_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    let g0 : V.{0} → V.{0} := fun x =>
      letI := Classical.propDecidable
      if h : V.mem x s0 then
        Classical.choose (exists_liftV_of_mem (hF0 x h ▸ hg (liftV x) (liftV_mem_iff.mpr h)))
      else V.empty
    have hg0 : ∀ x, V.mem x s0 → V.mem (g0 x) (F0 x) ∧ g (liftV x) = liftV (g0 x) := fun x hx => by
      dsimp only [g0]; rw [dif_pos hx]
      exact Classical.choose_spec (exists_liftV_of_mem (hF0 x hx ▸ hg (liftV x) (liftV_mem_iff.mpr hx)))
    have hfunEq : vFun (liftV s0) g = liftV (vFun s0 g0) := by
      apply V.ext; intro z
      rw [vFun, mem_vImage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases exists_liftV_of_mem hx with ⟨x0, hx0, rfl⟩
        rw [(hg0 x0 hx0).2, ← liftV_kpair, liftV_mem_iff]
        exact mem_vImage.mpr ⟨x0, hx0, rfl⟩
      · intro hz
        rcases exists_liftV_of_mem hz with ⟨p0, hp0, rfl⟩
        rcases mem_vImage.mp hp0 with ⟨x0, hx0, rfl⟩
        rw [liftV_kpair]
        exact ⟨liftV x0, liftV_mem_iff.mpr hx0, by rw [(hg0 x0 hx0).2]⟩
    rw [hfunEq, liftV_mem_iff, mem_vPi_iff]
    exact ⟨g0, fun x hx => (hg0 x hx).1, rfl⟩
  · intro hfn
    rcases exists_liftV_of_mem hfn with ⟨fn0, hfn0, rfl⟩
    rcases mem_vPi_iff.mp hfn0 with ⟨g0, hg0, rfl⟩
    refine ⟨fun x =>
      letI := Classical.propDecidable
      if h : ∃ x0, x = liftV x0 then liftV (g0 (Classical.choose h)) else V.empty, ?_, ?_⟩
    · intro x hx
      rcases exists_liftV_of_mem hx with ⟨x0, hx0, rfl⟩
      dsimp only
      have hex : ∃ y0, liftV x0 = liftV y0 := ⟨x0, rfl⟩
      rw [dif_pos hex, liftV_inj (Classical.choose_spec hex).symm, hF0 x0 hx0, liftV_mem_iff]
      exact hg0 x0 hx0
    · apply V.ext; intro z
      change V.mem z (liftV (vFun s0 g0)) ↔
        V.mem z (vImage (liftV s0) (fun x => kpair x (letI := Classical.propDecidable; if h : ∃ x0, x = liftV x0 then liftV (g0 (Classical.choose h)) else V.empty)))
      rw [mem_vImage]
      constructor
      · intro hz
        rcases exists_liftV_of_mem hz with ⟨p0, hp0, rfl⟩
        rcases mem_vImage.mp hp0 with ⟨x0, hx0, rfl⟩
        rw [liftV_kpair]
        refine ⟨liftV x0, liftV_mem_iff.mpr hx0, ?_⟩
        dsimp only
        have hex : ∃ y0, liftV x0 = liftV y0 := ⟨x0, rfl⟩
        rw [dif_pos hex, liftV_inj (Classical.choose_spec hex).symm]
      · rintro ⟨x, hx, rfl⟩
        rcases exists_liftV_of_mem hx with ⟨x0, hx0, rfl⟩
        have hex : ∃ y0, liftV x0 = liftV y0 := ⟨x0, rfl⟩
        rw [dif_pos hex, liftV_inj (Classical.choose_spec hex).symm, ← liftV_kpair, liftV_mem_iff]
        exact mem_vImage.mpr ⟨x0, hx0, rfl⟩

theorem smallSet_sigma {S : W} {F : W → W} (hS : SmallSet S)
    (hF : ∀ x, V.mem x S → SmallSet (F x)) : SmallSet (vSigma S F) := by
  rcases hS with ⟨s0, rfl⟩
  let F0 : V.{0} → V.{0} := fun x =>
    letI := Classical.propDecidable
    if h : V.mem x s0 then Classical.choose (hF (liftV x) (liftV_mem_iff.mpr h)) else V.empty
  have hF0 : ∀ x, V.mem x s0 → F (liftV x) = liftV (F0 x) := fun x hx => by
    dsimp only [F0]; rw [dif_pos hx]; exact Classical.choose_spec (hF (liftV x) (liftV_mem_iff.mpr hx))
  refine ⟨vSigma s0 F0, ?_⟩
  apply V.ext; intro z
  rw [mem_vSigma_iff]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases exists_liftV_of_mem ha with ⟨a0, ha0, rfl⟩
    rw [hF0 a0 ha0] at hb
    rcases exists_liftV_of_mem hb with ⟨b0, hb0, rfl⟩
    rw [← liftV_kpair, liftV_mem_iff, mem_vSigma_iff]
    exact ⟨a0, b0, ha0, hb0, rfl⟩
  · intro hz
    rcases exists_liftV_of_mem hz with ⟨z0, hz0, rfl⟩
    rcases mem_vSigma_iff.mp hz0 with ⟨a0, b0, ha0, hb0, rfl⟩
    rw [liftV_kpair]
    exact ⟨liftV a0, liftV b0, liftV_mem_iff.mpr ha0, hF0 a0 ha0 ▸ liftV_mem_iff.mpr hb0, rfl⟩

theorem EqvGen.mem_left_right {S : V.{u}} {R : V.{u} → V.{u} → Prop} {x y : V.{u}}
    (h : EqvGen S R x y) : V.mem x S ∧ V.mem y S := by
  induction h with
  | rel hx hy _ => exact ⟨hx, hy⟩
  | refl hx => exact ⟨hx, hx⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem smallSet_quot {S : W} {R : W → W → Prop} (hS : SmallSet S) :
    SmallSet (vQuotSet S R) := by
  rcases hS with ⟨s0, rfl⟩
  let R0 : V.{0} → V.{0} → Prop := fun x y => R (liftV x) (liftV y)
  have hEqv : ∀ a b : V.{0}, EqvGen s0 R0 a b ↔ EqvGen (liftV s0) R (liftV a) (liftV b) := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel hx hy hr => exact .rel (liftV_mem_iff.mpr hx) (liftV_mem_iff.mpr hy) hr
      | refl hx => exact .refl (liftV_mem_iff.mpr hx)
      | symm _ ih => exact .symm ih
      | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    · intro h
      have hgen : ∀ x y : W, EqvGen (liftV s0) R x y →
          ∀ a0 b0 : V.{0}, x = liftV a0 → y = liftV b0 → EqvGen s0 R0 a0 b0 := by
        intro x y he
        induction he with
        | rel hx hy hr =>
          rintro a0 b0 rfl rfl
          exact .rel (liftV_mem_iff.mp hx) (liftV_mem_iff.mp hy) hr
        | refl hx =>
          rintro a0 b0 rfl heq
          rw [liftV_inj heq]
          exact .refl (liftV_mem_iff.mp (heq ▸ hx))
        | symm _ ih =>
          rintro a0 b0 rfl rfl
          exact .symm (ih b0 a0 rfl rfl)
        | trans h1 _ ih1 ih2 =>
          rintro a0 b0 rfl rfl
          rcases exists_liftV_of_mem h1.mem_left_right.2 with ⟨m0, _, hm0⟩
          exact .trans (ih1 a0 m0 rfl hm0) (ih2 m0 b0 hm0 rfl)
      exact hgen (liftV a) (liftV b) h a b rfl rfl
  have hClass : ∀ a0 : V.{0}, vQuotClass (liftV s0) R (liftV a0) = liftV (vQuotClass s0 R0 a0) := by
    intro a0
    apply V.ext; intro z
    rw [vQuotClass, mem_vSep]
    constructor
    · rintro ⟨hz, he⟩
      rcases exists_liftV_of_mem hz with ⟨z0, hz0, rfl⟩
      rw [liftV_mem_iff, vQuotClass, mem_vSep]
      exact ⟨hz0, (hEqv a0 z0).mpr he⟩
    · intro hz
      rcases exists_liftV_of_mem hz with ⟨z0, hz0, rfl⟩
      rw [vQuotClass, mem_vSep] at hz0
      exact ⟨liftV_mem_iff.mpr hz0.1, (hEqv a0 z0).mp hz0.2⟩
  refine ⟨vQuotSet s0 R0, ?_⟩
  apply V.ext; intro z
  rw [vQuotSet, mem_vImage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases exists_liftV_of_mem hx with ⟨x0, hx0, rfl⟩
    rw [hClass x0, liftV_mem_iff, vQuotSet, mem_vImage]
    exact ⟨x0, hx0, rfl⟩
  · intro hz
    rcases exists_liftV_of_mem hz with ⟨c0, hc0, rfl⟩
    rcases mem_vImage.mp hc0 with ⟨x0, hx0, rfl⟩
    exact ⟨liftV x0, liftV_mem_iff.mpr hx0, (hClass x0).symm⟩

/-! ### Interpreter `eval` and Substitution Lemmas -/

def envCons (x : W) (ρ : Nat → W) : Nat → W
  | 0 => x
  | n + 1 => ρ n

noncomputable def evalNatRec (z s : W) : Nat → W
  | 0 => z
  | k + 1 => vApp (vApp s (vNatVal k)) (evalNatRec z s k)

noncomputable def evalAccRec (S : W) (R : W → W → Prop) (step : W)
    {a : W} (h : Acc (fun y x => V.mem y S ∧ V.mem x S ∧ R y x) a) : W :=
  @Acc.rec W (fun y x => V.mem y S ∧ V.mem x S ∧ R y x) (fun _ _ => W)
    (fun x _ ih =>
      let fArg := vFun S (fun y =>
        vFun (vPrfSet (letI := Classical.propDecidable; if R y x then v1 else v0)) (fun _ => v0))
      let ihArg := vFun S (fun y =>
        vFun (vPrfSet (letI := Classical.propDecidable; if R y x then v1 else v0)) (fun _ =>
          letI := Classical.propDecidable
          if hrel : V.mem y S ∧ V.mem x S ∧ R y x then ih y hrel else V.empty))
      vApp (vApp (vApp step x) fArg) ihArg)
    a h

/-- Total, structurally recursive interpreter of `CicS.Term` into `W = V.{1}`,
    parameterized by `tagDistinct : Bool`:
    - `empty1 ↦ mkTy V.empty false`
    - `empty2 ↦ mkTy V.empty tagDistinct`. -/
noncomputable def eval (tagDistinct : Bool) (ρ : Nat → W) : CicS.Term → W
  | .var x => ρ x
  | .type 0 => vType0Code
  | .type (_ + 1) => mkTy V.empty false
  | .prop => mkTy vPropSet false
  | .pTrue => v1
  | .pFalse => v0
  | .pForall A P =>
      let S := carrierOf (eval tagDistinct ρ A)
      letI := Classical.propDecidable
      if ∀ x, V.mem x S → eval tagDistinct (envCons x ρ) P = v1 then v1 else v0
  | .prf p => mkTy (vPrfSet (eval tagDistinct ρ p)) false
  | .prfTrue => v0
  | .prfFalseElim _ _ => V.empty
  | .pForallLam _ _ => v0
  | .pForallApp _ _ _ _ => v0
  | .propext _ _ _ _ => v0
  | .empty => mkTy V.empty false
  | .emptyRec _ _ => V.empty
  | .empty1 => mkTy V.empty false
  | .empty1Rec _ _ => V.empty
  | .empty2 => mkTy V.empty tagDistinct
  | .empty2Rec _ _ => V.empty
  | .unit => mkTy vUnitSet false
  | .unitTT => v0
  | .bool => mkTy vBoolSet false
  | .btrue => v1
  | .bfalse => v0
  | .boolRec _ t f b =>
      letI := Classical.propDecidable
      if eval tagDistinct ρ b = v1 then eval tagDistinct ρ t else eval tagDistinct ρ f
  | .nat => mkTy vNatSet false
  | .nzero => vNatVal 0
  | .nsucc n =>
      let nv := eval tagDistinct ρ n
      letI := Classical.propDecidable
      if h : ∃ k : Nat, nv = vNatVal k then vNatVal (Classical.choose h + 1) else vNatVal 0
  | .natRec _ z s n =>
      let nv := eval tagDistinct ρ n
      let zv := eval tagDistinct ρ z
      let sv := eval tagDistinct ρ s
      letI := Classical.propDecidable
      if h : ∃ k : Nat, nv = vNatVal k then evalNatRec zv sv (Classical.choose h) else zv
  | .pi A B =>
      let S := carrierOf (eval tagDistinct ρ A)
      mkTy (vPi S (fun x => carrierOf (eval tagDistinct (envCons x ρ) B))) false
  | .lam A b =>
      let S := carrierOf (eval tagDistinct ρ A)
      vFun S (fun x => eval tagDistinct (envCons x ρ) b)
  | .app f a =>
      vApp (eval tagDistinct ρ f) (eval tagDistinct ρ a)
  | .sigma A B =>
      let S := carrierOf (eval tagDistinct ρ A)
      mkTy (vSigma S (fun x => carrierOf (eval tagDistinct (envCons x ρ) B))) false
  | .pair a b => kpair (eval tagDistinct ρ a) (eval tagDistinct ρ b)
  | .fst p => kFst (eval tagDistinct ρ p)
  | .snd p => kSnd (eval tagDistinct ρ p)
  | .rec1 A => mkTy (carrierOf (eval tagDistinct ρ A)) false
  | .mkRec1 a => eval tagDistinct ρ a
  | .proj1 r => eval tagDistinct ρ r
  | .eq _ a b =>
      letI := Classical.propDecidable
      if eval tagDistinct ρ a = eval tagDistinct ρ b then v1 else v0
  | .refl _ _ => v0
  | .eqRec _ _ _ _ _ u => eval tagDistinct ρ u
  | .quot A R =>
      let S := carrierOf (eval tagDistinct ρ A)
      let Rv := eval tagDistinct ρ R
      mkTy (vQuotSet S (fun x y => vApp (vApp Rv x) y = v1)) false
  | .quotMk A R a =>
      let S := carrierOf (eval tagDistinct ρ A)
      let Rv := eval tagDistinct ρ R
      vQuotClass S (fun x y => vApp (vApp Rv x) y = v1) (eval tagDistinct ρ a)
  | .quotLift _ _ _ f _ q =>
      let fv := eval tagDistinct ρ f
      let qv := eval tagDistinct ρ q
      letI := Classical.propDecidable
      if h : ∃ a, V.mem a qv then vApp fv (Classical.choose h) else V.empty
  | .quotSound _ _ _ _ _ => v0
  | .acc A R a =>
      let S := carrierOf (eval tagDistinct ρ A)
      let Rv := eval tagDistinct ρ R
      let av := eval tagDistinct ρ a
      letI := Classical.propDecidable
      if Acc (fun y x => V.mem y S ∧ V.mem x S ∧ vApp (vApp Rv y) x = v1) av then v1 else v0
  | .accIntro _ _ _ _ => v0
  | .accRec A R _ a _ step =>
      let S := carrierOf (eval tagDistinct ρ A)
      let Rv := eval tagDistinct ρ R
      let av := eval tagDistinct ρ a
      let sv := eval tagDistinct ρ step
      letI := Classical.propDecidable
      if h : Acc (fun y x => V.mem y S ∧ V.mem x S ∧ vApp (vApp Rv y) x = v1) av then
        evalAccRec S (fun y x => vApp (vApp Rv y) x = v1) sv h
      else V.empty
  | .nonempty A =>
      let S := carrierOf (eval tagDistinct ρ A)
      letI := Classical.propDecidable
      if ∃ x, V.mem x S then v1 else v0
  | .nonemptyIntro _ _ => v0
  | .choice A _ =>
      let S := carrierOf (eval tagDistinct ρ A)
      letI := Classical.propDecidable
      if h : ∃ x, V.mem x S then Classical.choose h else V.empty

theorem envCons_ext {x : W} {ρ₁ ρ₂ : Nat → W} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, envCons x ρ₁ n = envCons x ρ₂ n
  | 0 => rfl
  | n + 1 => h n

theorem eval_ext (td : Bool) {ρ₁ ρ₂ : Nat → W} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t, eval td ρ₁ t = eval td ρ₂ t := by
  intro t
  have hfun : ρ₁ = ρ₂ := funext h
  rw [hfun]

theorem eval_ren (td : Bool) (σ : Nat → Nat) :
    ∀ (t : CicS.Term) (ρ : Nat → W),
      eval td ρ (CicS.ren σ t) = eval td (fun x => ρ (σ x)) t := by
  intro t
  induction t generalizing σ with
  | var x => intro ρ; rfl
  | type u => intro ρ; cases u <;> rfl
  | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2 | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => intro _; rfl
  | pForall A P ihA ihP =>
    intro ρ; dsimp only [CicS.ren, eval]
    rw [ihA]
    have hP : ∀ x, eval td (envCons x ρ) (CicS.ren (CicS.liftRen σ) P) =
        eval td (envCons x (fun y => ρ (σ y))) P := fun x => by
      rw [ihP]; apply eval_ext; intro n; cases n <;> rfl
    have hiff : (∀ x, V.mem x (carrierOf (eval td (fun x => ρ (σ x)) A)) →
          eval td (envCons x ρ) (CicS.ren (CicS.liftRen σ) P) = v1) ↔
        (∀ x, V.mem x (carrierOf (eval td (fun x => ρ (σ x)) A)) →
          eval td (envCons x (fun y => ρ (σ y))) P = v1) :=
      ⟨fun hall x hx => (hP x) ▸ hall x hx, fun hall x hx => (hP x).symm ▸ hall x hx⟩
    rw [propext hiff]
  | prf p ih | nsucc p ih | fst p ih | snd p ih | rec1 p ih | mkRec1 p ih
  | proj1 p ih | nonempty p ih =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ih]
  | prfFalseElim _ _ _ _ | emptyRec _ _ _ _ | empty1Rec _ _ _ _ | empty2Rec _ _ _ _
  | pForallLam _ _ _ _ | nonemptyIntro _ _ _ _ =>
    intro _; rfl
  | pForallApp _ _ _ _ _ _ _ _ | propext _ _ _ _ _ _ _ _ | refl _ _ _ _
  | quotSound _ _ _ _ _ _ _ _ _ _ | accIntro _ _ _ _ _ _ _ _ =>
    intro _; rfl
  | choice A _ ihA _ =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihA]
  | boolRec _ t f b _ iht ihf ihb =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [iht, ihf, ihb]
  | natRec _ z s n _ ihz ihs ihn =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihz, ihs, ihn]
  | pi A B ihA ihB =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihA]
    have hB : ∀ x, eval td (envCons x ρ) (CicS.ren (CicS.liftRen σ) B) =
        eval td (envCons x (fun y => ρ (σ y))) B := fun x => by
      rw [ihB]; apply eval_ext; intro n; cases n <;> rfl
    simp only [hB]
  | lam A b ihA ihb =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihA]
    have hb : ∀ x, eval td (envCons x ρ) (CicS.ren (CicS.liftRen σ) b) =
        eval td (envCons x (fun y => ρ (σ y))) b := fun x => by
      rw [ihb]; apply eval_ext; intro n; cases n <;> rfl
    simp only [hb]
  | app f a ihf iha | pair f a ihf iha | quot f a ihf iha =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihf, iha]
  | sigma A B ihA ihB =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihA]
    have hB : ∀ x, eval td (envCons x ρ) (CicS.ren (CicS.liftRen σ) B) =
        eval td (envCons x (fun y => ρ (σ y))) B := fun x => by
      rw [ihB]; apply eval_ext; intro n; cases n <;> rfl
    simp only [hB]
  | eq _ a b _ iha ihb =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [iha, ihb]
  | eqRec _ _ _ _ _ u _ _ _ _ _ ihu =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihu]
  | quotMk A R a ihA ihR iha | acc A R a ihA ihR iha =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihA, ihR, iha]
  | quotLift _ _ _ f _ q _ _ _ ihf _ ihq =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihf, ihq]
  | accRec A R _ a _ step ihA ihR _ iha _ ihstep =>
    intro ρ; dsimp only [CicS.ren, eval]; rw [ihA, ihR, iha, ihstep]

theorem eval_shift (td : Bool) (x : W) (ρ : Nat → W) (t : CicS.Term) :
    eval td (envCons x ρ) (CicS.shift t) = eval td ρ t := by
  dsimp only [CicS.shift]
  rw [eval_ren]
  rfl

theorem eval_subst (td : Bool) (σ : Nat → CicS.Term) :
    ∀ (t : CicS.Term) (ρ : Nat → W),
      eval td ρ (CicS.subst σ t) = eval td (fun x => eval td ρ (σ x)) t := by
  intro t
  induction t generalizing σ with
  | var x => intro ρ; rfl
  | type u => intro ρ; cases u <;> rfl
  | prop | pTrue | pFalse | prfTrue | empty | empty1 | empty2 | unit | unitTT
  | bool | btrue | bfalse | nat | nzero => intro _; rfl
  | pForall A P ihA ihP =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA]
    have hP : ∀ x, eval td (envCons x ρ) (CicS.subst (CicS.liftSub σ) P) =
        eval td (envCons x (fun y => eval td ρ (σ y))) P := fun x => by
      rw [ihP]; apply eval_ext; intro n; cases n with
      | zero => rfl
      | succ k => exact eval_shift td x ρ (σ k)
    have hiff : (∀ x, V.mem x (carrierOf (eval td (fun y => eval td ρ (σ y)) A)) →
          eval td (envCons x ρ) (CicS.subst (CicS.liftSub σ) P) = v1) ↔
        (∀ x, V.mem x (carrierOf (eval td (fun y => eval td ρ (σ y)) A)) →
          eval td (envCons x (fun y => eval td ρ (σ y))) P = v1) :=
      ⟨fun hall x hx => (hP x) ▸ hall x hx, fun hall x hx => (hP x).symm ▸ hall x hx⟩
    rw [propext hiff]
  | prf p ih | nsucc p ih | fst p ih | snd p ih | rec1 p ih | mkRec1 p ih
  | proj1 p ih | nonempty p ih =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ih]
  | prfFalseElim _ _ _ _ | emptyRec _ _ _ _ | empty1Rec _ _ _ _ | empty2Rec _ _ _ _
  | pForallLam _ _ _ _ | nonemptyIntro _ _ _ _ =>
    intro _; rfl
  | pForallApp _ _ _ _ _ _ _ _ | propext _ _ _ _ _ _ _ _ | refl _ _ _ _
  | quotSound _ _ _ _ _ _ _ _ _ _ | accIntro _ _ _ _ _ _ _ _ =>
    intro _; rfl
  | choice A _ ihA _ =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA]
  | boolRec _ t f b _ iht ihf ihb =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [iht, ihf, ihb]
  | natRec _ z s n _ ihz ihs ihn =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihz, ihs, ihn]
  | pi A B ihA ihB =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA]
    have hB : ∀ x, eval td (envCons x ρ) (CicS.subst (CicS.liftSub σ) B) =
        eval td (envCons x (fun y => eval td ρ (σ y))) B := fun x => by
      rw [ihB]; apply eval_ext; intro n; cases n with
      | zero => rfl
      | succ k => exact eval_shift td x ρ (σ k)
    simp only [hB]
  | lam A b ihA ihb =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA]
    have hb : ∀ x, eval td (envCons x ρ) (CicS.subst (CicS.liftSub σ) b) =
        eval td (envCons x (fun y => eval td ρ (σ y))) b := fun x => by
      rw [ihb]; apply eval_ext; intro n; cases n with
      | zero => rfl
      | succ k => exact eval_shift td x ρ (σ k)
    simp only [hb]
  | app f a ihf iha | pair f a ihf iha | quot f a ihf iha =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihf, iha]
  | sigma A B ihA ihB =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA]
    have hB : ∀ x, eval td (envCons x ρ) (CicS.subst (CicS.liftSub σ) B) =
        eval td (envCons x (fun y => eval td ρ (σ y))) B := fun x => by
      rw [ihB]; apply eval_ext; intro n; cases n with
      | zero => rfl
      | succ k => exact eval_shift td x ρ (σ k)
    simp only [hB]
  | eq _ a b _ iha ihb =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [iha, ihb]
  | eqRec _ _ _ _ _ u _ _ _ _ _ ihu =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihu]
  | quotMk A R a ihA ihR iha | acc A R a ihA ihR iha =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA, ihR, iha]
  | quotLift _ _ _ f _ q _ _ _ ihf _ ihq =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihf, ihq]
  | accRec A R _ a _ step ihA ihR _ iha _ ihstep =>
    intro ρ; dsimp only [CicS.subst, eval]; rw [ihA, ihR, iha, ihstep]

theorem eval_subst0 (td : Bool) (ρ : Nat → W) (a b : CicS.Term) :
    eval td ρ (CicS.subst0 a b) = eval td (envCons (eval td ρ a) ρ) b := by
  dsimp only [CicS.subst0]
  rw [eval_subst]
  apply eval_ext
  intro x
  cases x <;> rfl

/-! ### Semantic Soundness of `HasTypeS1` in `VModel (tagDistinct : Bool)` -/

/-- A context is well-formed for level ≤ 1 when no entry is `.type 1`. -/
def WfCtx1 (Γ : CicS.Ctx) : Prop :=
  ∀ x T, CicS.lookup Γ x = some T → T ≠ .type 1

theorem wfCtx1_nil : WfCtx1 [] := fun _ _ h => by cases h

theorem wfCtx1_cons {Γ A} (hΓ : WfCtx1 Γ) (hA : A ≠ .type 1) : WfCtx1 (A :: Γ) := by
  intro x T hx
  cases x with
  | zero =>
    dsimp only [CicS.lookup] at hx
    injection hx with hx
    subst hx
    intro heq
    cases A <;> simp [CicS.shift, CicS.ren] at heq
    exact hA (congrArg CicS.Term.type heq)
  | succ n =>
    dsimp only [CicS.lookup] at hx
    cases hln : CicS.lookup Γ n with
    | none => rw [hln] at hx; cases hx
    | some B =>
      rw [hln] at hx
      dsimp only [Option.map] at hx
      injection hx with hx
      subst hx
      have hB := hΓ n B hln
      intro heq
      cases B <;> simp [CicS.shift, CicS.ren] at heq
      exact hB (congrArg CicS.Term.type heq)

private theorem subst0_ne_type1 {a B : CicS.Term} (ha : a ≠ .type 1) (hB : B ≠ .type 1) :
    CicS.subst0 a B ≠ .type 1 := by
  intro hc
  cases B with
  | var x =>
    cases x with
    | zero => exact ha hc
    | succ _ => cases hc
  | type u => exact hB hc
  | _ => cases hc

/- No well-typed term or conversion in `HasTypeS1` (under `WfCtx1 Γ`) is `.type 1`. -/
mutual
  theorem HasTypeS1.ne_type1 {Γ t A} (h : HasTypeS1 Γ t A) (hΓ : WfCtx1 Γ) :
      t ≠ .type 1 := by
    match h with
    | .var _ => intro hc; cases hc
    | .conv _ ht _ => exact ht.ne_type1 hΓ
    | .type0 | .prop | .pTrue | .pFalse | .pForall _ _ _ | .prf _ | .prfTrue
    | .prfFalseElim _ _ _ | .pForallLam _ _ _ _ | .pForallApp _ _ _ _ _ | .propext _ _ _ _
    | .empty | .emptyRec _ _ _ | .empty1 | .empty1Rec _ _ _ | .empty2 | .empty2Rec _ _ _
    | .unit | .unitTT | .bool | .btrue | .bfalse | .boolRec _ _ _ _ _
    | .nat | .nzero | .nsucc _ | .natRec _ _ _ _ _
    | .pi _ _ _ _ | .lam _ _ _ _ _ | .app _ _ _ _ _ _
    | .sigma _ _ _ _ | .pair _ _ _ _ _ _ | .fst _ _ _ _ _ | .snd _ _ _ _ _
    | .rec1 _ _ | .mkRec1 _ _ _ | .proj1 _ _ _
    | .eq _ _ _ _ | .refl _ _ _ | .eqRec _ _ _ _ _ _ _ _
    | .quot _ _ _ | .quotMk _ _ _ _ | .quotLift _ _ _ _ _ _ _ _ | .quotSound _ _ _ _ _ _
    | .acc _ _ _ _ | .accIntro _ _ _ _ _ | .accRec _ _ _ _ _ _ _ _
    | .nonempty _ _ | .nonemptyIntro _ _ _ | .choice _ _ _ =>
      intro hc; cases hc

  theorem DefConvS1.ne_type1 {Γ t u A} (h : DefConvS1 Γ t u A) (hΓ : WfCtx1 Γ) :
      t ≠ .type 1 ∧ u ≠ .type 1 := by
    match h with
    | .refl ht => exact ⟨ht.ne_type1 hΓ, ht.ne_type1 hΓ⟩
    | .symm h1 => have ⟨a, b⟩ := h1.ne_type1 hΓ; exact ⟨b, a⟩
    | .trans h1 h2 => exact ⟨(h1.ne_type1 hΓ).1, (h2.ne_type1 hΓ).2⟩
    | .conv_ty _ h1 _ => exact h1.ne_type1 hΓ
    | .beta_pi _ _ hA _ hb ha =>
      refine ⟨(by intro hc; cases hc), ?_⟩
      exact subst0_ne_type1 (ha.ne_type1 hΓ) (hb.ne_type1 (wfCtx1_cons hΓ (hA.ne_type1 hΓ)))
    | .beta_fst _ _ _ _ ha _ => exact ⟨(by intro hc; cases hc), ha.ne_type1 hΓ⟩
    | .beta_snd _ _ _ _ _ hb => exact ⟨(by intro hc; cases hc), hb.ne_type1 hΓ⟩
    | .beta_proj1 _ _ ha => exact ⟨(by intro hc; cases hc), ha.ne_type1 hΓ⟩
    | .beta_bool_true _ _ ht _ => exact ⟨(by intro hc; cases hc), ht.ne_type1 hΓ⟩
    | .beta_bool_false _ _ _ hf => exact ⟨(by intro hc; cases hc), hf.ne_type1 hΓ⟩
    | .beta_nat_zero _ _ hz _ => exact ⟨(by intro hc; cases hc), hz.ne_type1 hΓ⟩
    | .beta_nat_succ _ _ _ _ _ => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
    | .pi_eta _ _ _ _ hf => exact ⟨hf.ne_type1 hΓ, (by intro hc; cases hc)⟩
    | .sigma_eta _ _ _ _ hp => exact ⟨hp.ne_type1 hΓ, (by intro hc; cases hc)⟩
    | .rec1_eta _ _ hr => exact ⟨hr.ne_type1 hΓ, (by intro hc; cases hc)⟩
    | .prf_irrel _ hu hv => exact ⟨hu.ne_type1 hΓ, hv.ne_type1 hΓ⟩
    | .empty_irrel hu hv => exact ⟨hu.ne_type1 hΓ, hv.ne_type1 hΓ⟩
    | .cong_pi _ _ _ _ => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
    | .cong_sigma _ _ _ _ => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
    | .cong_rec1 _ _ => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
    | .cong_prf _ => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
    | .cong_app _ _ _ _ _ _ => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
end

/-- Environment satisfaction `EnvOk td ρ Γ`: every variable `x` bound to `A` in `Γ`
    evaluates to an element of `carrierOf (eval td ρ A)`. -/
def EnvOk (td : Bool) (ρ : Nat → W) (Γ : CicS.Ctx) : Prop :=
  ∀ x A, CicS.lookup Γ x = some A → V.mem (ρ x) (carrierOf (eval td ρ A))

theorem envOk_nil (td : Bool) (ρ : Nat → W) : EnvOk td ρ [] :=
  fun _ _ h => by cases h

theorem envOk_cons {td : Bool} {ρ : Nat → W} {Γ : CicS.Ctx} {A : CicS.Term} {x : W}
    (hρ : EnvOk td ρ Γ) (hx : V.mem x (carrierOf (eval td ρ A))) :
    EnvOk td (envCons x ρ) (A :: Γ) := by
  intro n T hn
  cases n with
  | zero =>
    dsimp only [CicS.lookup] at hn
    injection hn with hn; subst hn
    rw [eval_shift]
    exact hx
  | succ k =>
    dsimp only [CicS.lookup] at hn
    cases hln : CicS.lookup Γ k with
    | none => rw [hln] at hn; cases hn
    | some B =>
      rw [hln] at hn
      dsimp only [Option.map] at hn
      injection hn with hn; subst hn
      rw [eval_shift]
      exact hρ k B hln

/-- Semantic validity of `t : A` in `VModel td`:
    when `A = .type 1`, `t` is any level-1 set code (vacuously valid in `W = V.{1}`);
    for every other type `A` (including `A = .type 0` and all level-0 / level-1 types!),
    `eval td ρ t ∈ carrierOf (eval td ρ A)`! -/
def MemSem (td : Bool) (ρ : Nat → W) (t A : CicS.Term) : Prop :=
  if A = .type 1 then True else V.mem (eval td ρ t) (carrierOf (eval td ρ A))

private theorem memSem_of_ne {td : Bool} {ρ : Nat → W} {t A : CicS.Term}
    (hne : A ≠ .type 1) (h : MemSem td ρ t A) :
    V.mem (eval td ρ t) (carrierOf (eval td ρ A)) := by
  unfold MemSem at h; rw [if_neg hne] at h; exact h

private theorem memSem_mk {td : Bool} {ρ : Nat → W} {t A : CicS.Term}
    (h : V.mem (eval td ρ t) (carrierOf (eval td ρ A))) :
    MemSem td ρ t A := by
  unfold MemSem
  split
  · trivial
  · exact h

private theorem memSem_type0 {td : Bool} {ρ : Nat → W} {A : CicS.Term}
    (h : MemSem td ρ A (.type 0)) : SmallSet (carrierOf (eval td ρ A)) := by
  have hmem : V.mem (eval td ρ A) vType0Carrier := by
    have h1 := memSem_of_ne (by intro hc; cases hc) h
    simpa [eval, vType0Code, carrierOf_mkTy] using h1
  rcases mem_vType0.mp hmem with ⟨s, b, heq⟩
  rw [heq, carrierOf_mkTy]
  exact ⟨s, rfl⟩

private theorem memSem_type_small {td : Bool} {ρ : Nat → W} {A : CicS.Term} {u : Nat}
    (hu : u ≤ 1) (h : MemSem td ρ A (.type u)) :
    u = 0 → SmallSet (carrierOf (eval td ρ A)) := by
  intro hu0; subst hu0; exact memSem_type0 h

private theorem mkTy_mem_type {td : Bool} {ρ : Nat → W} {t : CicS.Term} {u : Nat}
    (hu : u ≤ 1)
    (heq : ∃ b, eval td ρ t = mkTy (carrierOf (eval td ρ t)) b)
    (hSmall : u = 0 → SmallSet (carrierOf (eval td ρ t))) :
    MemSem td ρ t (.type u) := by
  cases u with
  | zero =>
    apply memSem_mk
    dsimp only [eval, vType0Code]
    rw [carrierOf_mkTy, mem_vType0]
    rcases hSmall rfl with ⟨s, hs⟩
    rcases heq with ⟨b, hb⟩
    exact ⟨s, b, by rw [hb, hs]⟩
  | succ k =>
    cases k with
    | zero => unfold MemSem; rw [if_pos rfl]; trivial
    | succ m => omega

private theorem vPrfSet_eq_iff {p x : W} :
    V.mem x (vPrfSet p) ↔ p = v1 ∧ x = v0 := by
  unfold vPrfSet
  split
  · next h => rw [mem_vUnitSet]; exact ⟨fun hx => ⟨h, hx⟩, fun ⟨_, hx⟩ => hx⟩
  · next h =>
    exact ⟨fun hx => False.elim (V.not_mem_empty x hx), fun ⟨hp, _⟩ => False.elim (h hp)⟩

private theorem eval_vNatVal_succ (k : Nat) :
    (letI := Classical.propDecidable
     if h : ∃ m : Nat, (vNatVal k : W) = vNatVal m then vNatVal (Classical.choose h + 1) else vNatVal 0)
      = vNatVal (k + 1) := by
  have hex : ∃ m : Nat, (vNatVal k : W) = vNatVal m := ⟨k, rfl⟩
  rw [dif_pos hex]
  have hspec := vNatVal_inj (Classical.choose_spec hex)
  rw [← hspec]

private theorem eval_natRec_val (z s : W) (k : Nat) :
    (letI := Classical.propDecidable
     if h : ∃ m : Nat, (vNatVal k : W) = vNatVal m then evalNatRec z s (Classical.choose h) else z)
      = evalNatRec z s k := by
  have hex : ∃ m : Nat, (vNatVal k : W) = vNatVal m := ⟨k, rfl⟩
  rw [dif_pos hex]
  have hspec := vNatVal_inj (Classical.choose_spec hex)
  rw [← hspec]

private theorem eval_natStepTarget (td : Bool) (ρ : Nat → W) (C : CicS.Term) (k : Nat) (ihv : W) :
    eval td (envCons ihv (envCons (vNatVal k) ρ)) (CicS.natStepTarget C) =
      eval td (envCons (vNatVal (k + 1)) ρ) C := by
  dsimp only [CicS.natStepTarget]
  rw [eval_subst]
  apply eval_ext
  intro x
  cases x with
  | zero =>
    dsimp only [CicS.natStepSub, eval, envCons]
    exact eval_vNatVal_succ k
  | succ n => rfl

/- Soundness of `VModel (td : Bool)` for all of `HasTypeS1` and `DefConvS1`:
    Every well-typed term evaluates to a member of its type's carrier set in `W = V.{1}`,
    and every judgmental conversion evaluates to strict equality in `W = V.{1}`. -/
mutual
  theorem soundness_vmodel (td : Bool) {Γ t A} (h : HasTypeS1 Γ t A)
      (hΓ : WfCtx1 Γ) {ρ : Nat → W} (hρ : EnvOk td ρ Γ) :
      MemSem td ρ t A := by
    match h with
    | .var hx => exact memSem_mk (hρ _ _ hx)
    | .type0 => unfold MemSem; rw [if_pos rfl]; trivial
    | .prop =>
      apply mkTy_mem_type (Nat.zero_le 1) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro _; dsimp only [eval]; rw [carrierOf_mkTy]; exact smallSet_bool
    | .pTrue =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPropSet, mem_vUpair]; exact Or.inr rfl
    | .pFalse =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPropSet, mem_vUpair]; exact Or.inl rfl
    | .pForall _ _ _ =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPropSet, mem_vUpair]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | .prf _ =>
      apply mkTy_mem_type (Nat.zero_le 1) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro _; dsimp only [eval]; rw [carrierOf_mkTy]; exact smallSet_prf _
    | .prfTrue =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]; exact ⟨rfl, rfl⟩
    | .prfFalseElim _ _ hh =>
      have hhh := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hh hΓ hρ)
      dsimp only [eval] at hhh; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hhh
      exact False.elim (v0_ne_v1 hhh.1)
    | .pForallLam (A := A) (P := P) _ hA _ hb =>
      have hA_ne := hA.ne_type1 hΓ
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      refine ⟨?_, rfl⟩
      have hall : ∀ x, V.mem x (carrierOf (eval td ρ A)) → eval td (envCons x ρ) P = v1 := by
        intro x hx
        have hbx := memSem_of_ne (by intro hc; cases hc)
          (soundness_vmodel td hb (wfCtx1_cons hΓ hA_ne) (envOk_cons hρ hx))
        dsimp only [eval] at hbx; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hbx
        exact hbx.1
      rw [if_pos hall]
    | .pForallApp (A := A) (P := P) _ hA _ hf ha =>
      have hA_ne := hA.ne_type1 hΓ
      have hfm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hf hΓ hρ)
      have ham := memSem_of_ne hA_ne (soundness_vmodel td ha hΓ hρ)
      dsimp only [eval] at hfm; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hfm
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      refine ⟨?_, rfl⟩
      rw [eval_subst0]
      by_cases hall : ∀ x, V.mem x (carrierOf (eval td ρ A)) → eval td (envCons x ρ) P = v1
      · exact hall _ ham
      · rw [if_neg hall] at hfm; exact False.elim (v0_ne_v1 hfm.1)
    | .propext (P := P) (Q := Q) hP hQ hPQ hQP =>
      have hPm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hP hΓ hρ)
      have hQm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hQ hΓ hρ)
      have h1m := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hPQ hΓ hρ)
      have h2m := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hQP hΓ hρ)
      dsimp only [eval] at hPm hQm; rw [carrierOf_mkTy, vPropSet, mem_vUpair] at hPm hQm
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      refine ⟨?_, rfl⟩
      have heqPQ : eval td ρ P = eval td ρ Q := by
        rcases hPm with hP0 | hP1 <;> rcases hQm with hQ0 | hQ1
        · exact hP0.trans hQ0.symm
        · -- `P = v0`, `Q = v1`: apply `hQP` to `v0 ∈ vPrfSet v1` to get element of `vPrfSet v0 = ∅`!
          dsimp only [CicS.arrow, eval] at h2m
          rw [carrierOf_mkTy, mem_vPi_iff] at h2m
          rcases h2m with ⟨g, hg, _⟩
          have hmemQ : V.mem v0 (carrierOf (mkTy (vPrfSet (eval td ρ Q)) false)) := by
            rw [carrierOf_mkTy, vPrfSet_eq_iff]; exact ⟨hQ1, rfl⟩
          have hmemP := hg v0 hmemQ
          rw [eval_shift] at hmemP; dsimp only [eval] at hmemP
          rw [carrierOf_mkTy, vPrfSet_eq_iff] at hmemP
          exact False.elim (v0_ne_v1 (hP0.symm.trans hmemP.1))
        · dsimp only [CicS.arrow, eval] at h1m
          rw [carrierOf_mkTy, mem_vPi_iff] at h1m
          rcases h1m with ⟨g, hg, _⟩
          have hmemP : V.mem v0 (carrierOf (mkTy (vPrfSet (eval td ρ P)) false)) := by
            rw [carrierOf_mkTy, vPrfSet_eq_iff]; exact ⟨hP1, rfl⟩
          have hmemQ := hg v0 hmemP
          rw [eval_shift] at hmemQ; dsimp only [eval] at hmemQ
          rw [carrierOf_mkTy, vPrfSet_eq_iff] at hmemQ
          exact False.elim (v0_ne_v1 (hQ0.symm.trans hmemQ.1))
        · exact hP1.trans hQ1.symm
      rw [if_pos heqPQ]
    | .empty | .empty1 | .empty2 =>
      apply mkTy_mem_type (Nat.zero_le 1) ⟨_, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro _; dsimp only [eval]; rw [carrierOf_mkTy]; exact smallSet_empty
    | .emptyRec _ _ he | .empty1Rec _ _ he | .empty2Rec _ _ he =>
      have hem := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td he hΓ hρ)
      dsimp only [eval] at hem; rw [carrierOf_mkTy] at hem
      exact False.elim (V.not_mem_empty _ hem)
    | .unit =>
      apply mkTy_mem_type (Nat.zero_le 1) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro _; dsimp only [eval]; rw [carrierOf_mkTy]; exact smallSet_unit
    | .unitTT =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vUnitSet]
    | .bool =>
      apply mkTy_mem_type (Nat.zero_le 1) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro _; dsimp only [eval]; rw [carrierOf_mkTy]; exact smallSet_bool
    | .btrue =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vBoolSet]; exact Or.inr rfl
    | .bfalse =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vBoolSet]; exact Or.inl rfl
    | .boolRec _ hC ht hf hb =>
      have hC_ne := hC.ne_type1 (wfCtx1_cons hΓ (by intro hc; cases hc))
      have hbm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hb hΓ hρ)
      dsimp only [eval] at hbm; rw [carrierOf_mkTy, mem_vBoolSet] at hbm
      have htm := memSem_of_ne (subst0_ne_type1 (by intro hc; cases hc) hC_ne)
        (soundness_vmodel td ht hΓ hρ)
      have hfm := memSem_of_ne (subst0_ne_type1 (by intro hc; cases hc) hC_ne)
        (soundness_vmodel td hf hΓ hρ)
      rw [eval_subst0] at htm hfm
      apply memSem_mk
      rw [eval_subst0]
      dsimp only [eval] at htm hfm ⊢
      rcases hbm with hb0 | hb1
      · rw [hb0, if_neg v0_ne_v1]; exact hfm
      · rw [hb1, if_pos rfl]; exact htm
    | .nat =>
      apply mkTy_mem_type (Nat.zero_le 1) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro _; dsimp only [eval]; rw [carrierOf_mkTy]; exact smallSet_nat
    | .nzero =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vNatSet]; exact ⟨0, rfl⟩
    | .nsucc hn =>
      have hnm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hn hΓ hρ)
      dsimp only [eval] at hnm; rw [carrierOf_mkTy, mem_vNatSet] at hnm
      rcases hnm with ⟨k, hk⟩
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vNatSet]
      rw [hk, eval_vNatVal_succ]; exact ⟨k + 1, rfl⟩
    | .natRec (C := C) (z := z) (s := s) _ hC hz hs hn =>
      have hC_ne := hC.ne_type1 (wfCtx1_cons hΓ (by intro hc; cases hc))
      have hzm := memSem_of_ne (subst0_ne_type1 (by intro hc; cases hc) hC_ne)
        (soundness_vmodel td hz hΓ hρ)
      rw [eval_subst0] at hzm
      have hsm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hs hΓ hρ)
      have hnm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hn hΓ hρ)
      dsimp only [eval] at hnm; rw [carrierOf_mkTy, mem_vNatSet] at hnm
      rcases hnm with ⟨k, hk⟩
      have hind : ∀ m : Nat,
          V.mem (evalNatRec (eval td ρ z) (eval td ρ s) m)
            (carrierOf (eval td (envCons (vNatVal m) ρ) C)) := by
        intro m
        induction m with
        | zero => exact hzm
        | succ j ih =>
          dsimp only [evalNatRec]
          dsimp only [eval] at hsm
          rw [carrierOf_mkTy, mem_vPi_iff] at hsm
          rcases hsm with ⟨g1, hg1, hseq⟩
          have hjNat : V.mem (vNatVal j) (carrierOf (mkTy vNatSet false)) := by
            rw [carrierOf_mkTy, mem_vNatSet]; exact ⟨j, rfl⟩
          have hsj := hg1 (vNatVal j) hjNat
          rw [hseq, vApp_vFun hjNat, ← hseq]
          rw [carrierOf_mkTy, mem_vPi_iff] at hsj
          rcases hsj with ⟨g2, hg2, hsjeq⟩
          rw [hsjeq, vApp_vFun ih]
          have hres := hg2 _ ih
          rw [eval_natStepTarget] at hres
          exact hres
      apply memSem_mk
      rw [eval_subst0]
      dsimp only [eval]
      rw [hk, eval_natRec_val]
      exact hind k
    | .pi (u := u) (v := v) hu hv hA hB =>
      have hA_ne := hA.ne_type1 hΓ
      apply mkTy_mem_type (Nat.max_le.mpr ⟨hu, hv⟩) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro hmax
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero (hmax ▸ Nat.le_max_left _ _)
      have hv0 : v = 0 := Nat.eq_zero_of_le_zero (hmax ▸ Nat.le_max_right _ _)
      dsimp only [eval]; rw [carrierOf_mkTy]
      apply smallSet_pi (memSem_type_small hu (soundness_vmodel td hA hΓ hρ) hu0)
      intro x hx
      exact memSem_type_small hv (soundness_vmodel td hB (wfCtx1_cons hΓ hA_ne) (envOk_cons hρ hx)) hv0
    | .lam (b := b) _ _ hA hB hb =>
      have hA_ne := hA.ne_type1 hΓ
      have hB_ne := hB.ne_type1 (wfCtx1_cons hΓ hA_ne)
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vPi_iff]
      refine ⟨fun x => eval td (envCons x ρ) b, fun x hx => ?_, rfl⟩
      exact memSem_of_ne hB_ne (soundness_vmodel td hb (wfCtx1_cons hΓ hA_ne) (envOk_cons hρ hx))
    | .app _ _ hA hB hf ha =>
      have hA_ne := hA.ne_type1 hΓ
      have hfm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hf hΓ hρ)
      have ham := memSem_of_ne hA_ne (soundness_vmodel td ha hΓ hρ)
      dsimp only [eval] at hfm; rw [carrierOf_mkTy, mem_vPi_iff] at hfm
      rcases hfm with ⟨g, hg, hfeq⟩
      apply memSem_mk; dsimp only [eval]; rw [hfeq, vApp_vFun ham, eval_subst0]
      exact hg _ ham
    | .sigma (u := u) (v := v) hu hv hA hB =>
      have hA_ne := hA.ne_type1 hΓ
      apply mkTy_mem_type (Nat.max_le.mpr ⟨hu, hv⟩) ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro hmax
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero (hmax ▸ Nat.le_max_left _ _)
      have hv0 : v = 0 := Nat.eq_zero_of_le_zero (hmax ▸ Nat.le_max_right _ _)
      dsimp only [eval]; rw [carrierOf_mkTy]
      apply smallSet_sigma (memSem_type_small hu (soundness_vmodel td hA hΓ hρ) hu0)
      intro x hx
      exact memSem_type_small hv (soundness_vmodel td hB (wfCtx1_cons hΓ hA_ne) (envOk_cons hρ hx)) hv0
    | .pair (B := B) (a := a) _ _ hA hB ha hb =>
      have hA_ne := hA.ne_type1 hΓ
      have ham := memSem_of_ne hA_ne (soundness_vmodel td ha hΓ hρ)
      have hbm := soundness_vmodel td hb hΓ hρ
      have hsub_ne : CicS.subst0 a B ≠ .type 1 :=
        subst0_ne_type1 (ha.ne_type1 hΓ) (hB.ne_type1 (wfCtx1_cons hΓ hA_ne))
      have hbm' := memSem_of_ne hsub_ne hbm
      rw [eval_subst0] at hbm'
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, mem_vSigma_iff]
      exact ⟨_, _, ham, hbm', rfl⟩
    | .fst _ _ _ _ hp =>
      have hpm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hp hΓ hρ)
      dsimp only [eval] at hpm; rw [carrierOf_mkTy, mem_vSigma_iff] at hpm
      rcases hpm with ⟨a, b, ha, _, hpeq⟩
      apply memSem_mk; dsimp only [eval]; rw [hpeq, kFst_kpair]; exact ha
    | .snd _ _ _ _ hp =>
      have hpm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hp hΓ hρ)
      dsimp only [eval] at hpm; rw [carrierOf_mkTy, mem_vSigma_iff] at hpm
      rcases hpm with ⟨a, b, _, hb, hpeq⟩
      apply memSem_mk; dsimp only [eval]; rw [hpeq, kSnd_kpair, eval_subst0]
      dsimp only [eval]; rw [hpeq, kFst_kpair]; exact hb
    | .rec1 hu hA =>
      apply mkTy_mem_type hu ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro hu0; dsimp only [eval]; rw [carrierOf_mkTy]
      exact memSem_type_small hu (soundness_vmodel td hA hΓ hρ) hu0
    | .mkRec1 _ hA ha =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy]; exact ham
    | .proj1 _ _ hr =>
      have hrm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hr hΓ hρ)
      dsimp only [eval] at hrm; rw [carrierOf_mkTy] at hrm
      exact memSem_mk hrm
    | .eq _ _ _ _ =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPropSet, mem_vUpair]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | .refl _ _ _ =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      rw [if_pos rfl]; exact ⟨rfl, rfl⟩
    | .eqRec (P := P) (a := a) (b := b) _ _ hA hP ha hb hq hu =>
      have hqm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hq hΓ hρ)
      dsimp only [eval] at hqm; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hqm
      have heqab : eval td ρ a = eval td ρ b := by
        by_cases h' : eval td ρ a = eval td ρ b
        · exact h'
        · rw [if_neg h'] at hqm; exact False.elim (v0_ne_v1 hqm.1)
      have hsub_ne : CicS.subst0 a P ≠ .type 1 :=
        subst0_ne_type1 (ha.ne_type1 hΓ) (hP.ne_type1 (wfCtx1_cons hΓ (hA.ne_type1 hΓ)))
      have hum := memSem_of_ne hsub_ne (soundness_vmodel td hu hΓ hρ)
      apply memSem_mk; dsimp only [eval]
      rw [eval_subst0] at hum ⊢
      rw [← heqab]; exact hum
    | .quot hu hA _ =>
      apply mkTy_mem_type hu ⟨false, by dsimp only [eval]; rw [carrierOf_mkTy]⟩
      intro hu0; dsimp only [eval]; rw [carrierOf_mkTy]
      exact smallSet_quot (memSem_type_small hu (soundness_vmodel td hA hΓ hρ) hu0)
    | .quotMk _ hA _ ha =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vQuotSet, mem_vImage]
      exact ⟨_, ham, rfl⟩
    | .quotLift (A := A) (R := R) (q := q) _ _ _ _ _ hf _ hq =>
      have hfm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hf hΓ hρ)
      have hqm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hq hΓ hρ)
      dsimp only [CicS.arrow, eval] at hfm; rw [carrierOf_mkTy, mem_vPi_iff] at hfm
      dsimp only [eval] at hqm; rw [carrierOf_mkTy, vQuotSet, mem_vImage] at hqm
      rcases hfm with ⟨g, hg, hfeq⟩
      rcases hqm with ⟨a0, ha0, hqeq⟩
      apply memSem_mk; dsimp only [eval]
      have hex : ∃ a, V.mem a (eval td ρ q) := ⟨a0, hqeq ▸ vQuotClass_self_mem ha0⟩
      rw [dif_pos hex]
      have hspec : V.mem (Classical.choose hex)
          (vQuotClass (carrierOf (eval td ρ A)) (fun x y => vApp (vApp (eval td ρ R) x) y = v1) a0) :=
        hqeq ▸ Classical.choose_spec hex
      rw [vQuotClass, mem_vSep] at hspec
      rw [hfeq, vApp_vFun hspec.1]
      have hres := hg _ hspec.1
      rw [eval_shift] at hres; exact hres
    | .quotSound _ hA _ ha hb hh =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      have hbm := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td hb hΓ hρ)
      have hhm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hh hΓ hρ)
      dsimp only [eval] at hhm; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hhm
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      refine ⟨?_, rfl⟩
      rw [if_pos (vQuotClass_eq (.rel ham hbm hhm.1))]
    | .acc _ _ _ _ =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPropSet, mem_vUpair]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | .accIntro (A := A) (R := R) (a := a) _ hA _ ha hf =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      have hfm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hf hΓ hρ)
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      refine ⟨?_, rfl⟩
      have hacc : Acc (fun y x => V.mem y (carrierOf (eval td ρ A)) ∧
          V.mem x (carrierOf (eval td ρ A)) ∧ vApp (vApp (eval td ρ R) y) x = v1) (eval td ρ a) := by
        refine Acc.intro _ fun y ⟨hyS, _, hyR⟩ => ?_
        dsimp only [CicS.accIntroArgTy, eval] at hfm
        rw [carrierOf_mkTy, mem_vPi_iff] at hfm
        rcases hfm with ⟨g1, hg1, _⟩
        have h1 := hg1 y hyS
        rw [carrierOf_mkTy, mem_vPi_iff] at h1
        rcases h1 with ⟨g2, hg2, _⟩
        have hrMem : V.mem v0 (carrierOf (eval td (envCons y ρ)
            (.prf (.app (.app (CicS.shift R) (.var 0)) (CicS.shift a))))) := by
          dsimp only [eval]; rw [carrierOf_mkTy, eval_shift, eval_shift, vPrfSet_eq_iff]
          exact ⟨hyR, rfl⟩
        have h2 := hg2 v0 hrMem
        rw [eval_shift, eval_shift, eval_shift, eval_shift, carrierOf_mkTy, vPrfSet_eq_iff] at h2
        dsimp only [envCons] at h2
        by_cases haccY : Acc (fun y' x' => V.mem y' (carrierOf (eval td ρ A)) ∧
            V.mem x' (carrierOf (eval td ρ A)) ∧ vApp (vApp (eval td ρ R) y') x' = v1) y
        · exact haccY
        · rw [if_neg haccY] at h2; exact False.elim (v0_ne_v1 h2.1)
      rw [if_pos hacc]
    | .accRec (A := A) (R := R) (P := P) (a := a) (step := step) _ _ hA _ hP ha hh hstep =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      have hhm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hh hΓ hρ)
      have hsm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hstep hΓ hρ)
      dsimp only [eval] at hhm; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hhm
      let S := carrierOf (eval td ρ A)
      let Rv := eval td ρ R
      let rel : W → W → Prop := fun y x => V.mem y S ∧ V.mem x S ∧ vApp (vApp Rv y) x = v1
      have hAcc : Acc rel (eval td ρ a) := by
        by_cases h' : Acc rel (eval td ρ a)
        · exact h'
        · rw [if_neg h'] at hhm; exact False.elim (v0_ne_v1 hhm.1)
      have hind : ∀ x (hxAcc : Acc rel x), V.mem x S →
          V.mem (evalAccRec S (fun y x' => vApp (vApp Rv y) x' = v1) (eval td ρ step) hxAcc)
            (carrierOf (eval td (envCons x ρ) P)) := by
        intro x hxAcc
        induction hxAcc with
        | intro x hxInv ih =>
          intro hxS
          dsimp only [evalAccRec]
          dsimp only [CicS.accStepTy, eval] at hsm
          rw [carrierOf_mkTy, mem_vPi_iff] at hsm
          rcases hsm with ⟨g1, hg1, hseq⟩
          rw [hseq, vApp_vFun hxS, ← hseq]
          have h1 := hg1 x hxS
          rw [carrierOf_mkTy, mem_vPi_iff] at h1
          rcases h1 with ⟨g2, hg2, hg1eq⟩
          -- Show `fArg` is in `accIntroArgTy` at `x`
          let fArg := vFun S (fun y =>
            vFun (vPrfSet (letI := Classical.propDecidable; if vApp (vApp Rv y) x = v1 then v1 else v0))
              (fun _ => v0))
          have hfArgMem : V.mem fArg (carrierOf (eval td (envCons x ρ)
              (CicS.accIntroArgTy (CicS.shift A) (CicS.shift R) (.var 0)))) := by
            dsimp only [CicS.accIntroArgTy, eval]
            rw [eval_shift, carrierOf_mkTy, mem_vPi_iff]
            refine ⟨fun y => vFun (vPrfSet (letI := Classical.propDecidable; if vApp (vApp Rv y) x = v1 then v1 else v0)) (fun _ => v0),
              fun y hyS => ?_, rfl⟩
            dsimp only [eval]
            rw [eval_shift, eval_shift, eval_shift, carrierOf_mkTy, mem_vPi_iff]
            have hPrfEq : vPrfSet (vApp (vApp Rv y) x) =
                vPrfSet (letI := Classical.propDecidable; if vApp (vApp Rv y) x = v1 then v1 else v0) := by
              by_cases hr : vApp (vApp Rv y) x = v1
              · rw [hr, if_pos rfl]
              · unfold vPrfSet; rw [if_neg hr, if_neg hr, if_neg v0_ne_v1]
            refine ⟨fun _ => v0, fun r hrMem => ?_, by
              rw [carrierOf_mkTy]; dsimp only [eval, envCons]
              exact congrArg (fun D => vFun D (fun _ => v0)) hPrfEq.symm⟩
            dsimp only [eval, envCons] at hrMem ⊢
            rw [carrierOf_mkTy, vPrfSet_eq_iff] at hrMem
            rw [eval_shift, eval_shift, eval_shift, eval_shift, eval_shift, eval_shift,
                carrierOf_mkTy, vPrfSet_eq_iff]
            refine ⟨?_, rfl⟩
            rw [if_pos (hxInv y ⟨hyS, hxS, hrMem.1⟩)]
          rw [hg1eq, vApp_vFun hfArgMem]
          have h2 := hg2 fArg hfArgMem
          rw [carrierOf_mkTy, mem_vPi_iff] at h2
          rcases h2 with ⟨g3, hg3, hg2eq⟩
          -- Show `ihArg` is in `∀ y : A, R y x → P[y]`
          let ihArg := vFun S (fun y =>
            vFun (vPrfSet (letI := Classical.propDecidable; if vApp (vApp Rv y) x = v1 then v1 else v0))
              (fun _ =>
                letI := Classical.propDecidable
                if hrel : rel y x then evalAccRec S (fun y' x' => vApp (vApp Rv y') x' = v1) (eval td ρ step) (hxInv y hrel) else V.empty))
          have hihArgMem : V.mem ihArg (carrierOf (eval td (envCons fArg (envCons x ρ))
              (.pi (CicS.shift (CicS.shift A))
                (.pi (.prf (.app (.app (CicS.shift (CicS.shift (CicS.shift R))) (.var 0)) (.var 2)))
                  (CicS.ren (fun | 0 => 1 | n + 1 => n + 4) P))))) := by
            dsimp only [eval]
            rw [eval_shift, eval_shift, carrierOf_mkTy, mem_vPi_iff]
            refine ⟨fun y => vFun (vPrfSet (letI := Classical.propDecidable; if vApp (vApp Rv y) x = v1 then v1 else v0))
                (fun _ => letI := Classical.propDecidable
                  if hrel : rel y x then evalAccRec S (fun y' x' => vApp (vApp Rv y') x' = v1) (eval td ρ step) (hxInv y hrel) else V.empty),
              fun y hyS => ?_, rfl⟩
            dsimp only [eval]
            rw [eval_shift, eval_shift, eval_shift, carrierOf_mkTy, mem_vPi_iff]
            have hPrfEq : vPrfSet (vApp (vApp Rv y) x) =
                vPrfSet (letI := Classical.propDecidable; if vApp (vApp Rv y) x = v1 then v1 else v0) := by
              by_cases hr : vApp (vApp Rv y) x = v1
              · rw [hr, if_pos rfl]
              · unfold vPrfSet; rw [if_neg hr, if_neg hr, if_neg v0_ne_v1]
            refine ⟨fun _ => letI := Classical.propDecidable
                if hrel : rel y x then evalAccRec S (fun y' x' => vApp (vApp Rv y') x' = v1) (eval td ρ step) (hxInv y hrel) else V.empty,
              fun r hrMem => ?_, by
                rw [carrierOf_mkTy]; dsimp only [eval, envCons]
                exact congrArg (fun D => vFun D _) hPrfEq.symm⟩
            dsimp only [eval, envCons] at hrMem
            rw [carrierOf_mkTy, vPrfSet_eq_iff] at hrMem
            have hrel : rel y x := ⟨hyS, hxS, hrMem.1⟩
            rw [dif_pos hrel, eval_ren]
            have hEnvEq : (fun z => envCons r (envCons y (envCons fArg (envCons x ρ))) (match z with | 0 => 1 | n + 1 => n + 4)) =
                envCons y ρ := funext fun z => by cases z <;> rfl
            rw [hEnvEq]
            exact ih y hrel hyS
          rw [hg2eq]
          have hihArgMem' : V.mem ihArg _ := hihArgMem
          dsimp only [eval] at hihArgMem'
          have h3 := hg3 ihArg hihArgMem'
          rw [eval_ren] at h3
          rw [eval_ext td (ρ₂ := envCons x ρ) (fun z => by cases z <;> rfl) P] at h3
          exact (vApp_vFun (g := g3) hihArgMem').symm ▸ h3
      apply memSem_mk
      rw [eval_subst0]
      dsimp only [eval]
      rw [dif_pos hAcc]
      exact hind _ hAcc ham
    | .nonempty _ _ =>
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPropSet, mem_vUpair]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | .nonemptyIntro _ hA ha =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      apply memSem_mk; dsimp only [eval]; rw [carrierOf_mkTy, vPrfSet_eq_iff]
      rw [if_pos ⟨_, ham⟩]; exact ⟨rfl, rfl⟩
    | .choice (A := A) _ _ hh =>
      have hhm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hh hΓ hρ)
      dsimp only [eval] at hhm; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hhm
      have hex : ∃ x, V.mem x (carrierOf (eval td ρ A)) := by
        by_cases h' : ∃ x, V.mem x (carrierOf (eval td ρ A))
        · exact h'
        · rw [if_neg h'] at hhm; exact False.elim (v0_ne_v1 hhm.1)
      apply memSem_mk; dsimp only [eval]; rw [dif_pos hex]
      exact Classical.choose_spec hex
    | .conv _ ht hAB =>
      have ⟨hAne, hBne⟩ := hAB.ne_type1 hΓ
      have heq := soundness_defConv td hAB hΓ hρ
      have htm := memSem_of_ne hAne (soundness_vmodel td ht hΓ hρ)
      apply memSem_mk; rw [← heq]; exact htm

  theorem soundness_defConv (td : Bool) {Γ t u A} (h : DefConvS1 Γ t u A)
      (hΓ : WfCtx1 Γ) {ρ : Nat → W} (hρ : EnvOk td ρ Γ) :
      eval td ρ t = eval td ρ u := by
    match h with
    | .refl _ => rfl
    | .symm h1 => exact (soundness_defConv td h1 hΓ hρ).symm
    | .trans h1 h2 => exact (soundness_defConv td h1 hΓ hρ).trans (soundness_defConv td h2 hΓ hρ)
    | .conv_ty _ h1 _ => exact soundness_defConv td h1 hΓ hρ
    | .beta_pi _ _ hA _ _ ha =>
      have ham := memSem_of_ne (hA.ne_type1 hΓ) (soundness_vmodel td ha hΓ hρ)
      dsimp only [eval]; rw [vApp_vFun ham, eval_subst0]
    | .beta_fst _ _ _ _ _ _ => dsimp only [eval]; exact kFst_kpair _ _
    | .beta_snd _ _ _ _ _ _ => dsimp only [eval]; exact kSnd_kpair _ _
    | .beta_proj1 _ _ _ => rfl
    | .beta_bool_true _ _ _ _ => dsimp only [eval]; exact if_pos rfl
    | .beta_bool_false _ _ _ _ => dsimp only [eval]; exact if_neg v0_ne_v1
    | .beta_nat_zero _ _ _ _ =>
      dsimp only [eval]; rw [eval_natRec_val]; rfl
    | .beta_nat_succ _ _ _ _ hn =>
      have hnm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hn hΓ hρ)
      dsimp only [eval] at hnm; rw [carrierOf_mkTy, mem_vNatSet] at hnm
      rcases hnm with ⟨k, hk⟩
      dsimp only [eval]; rw [hk, eval_vNatVal_succ, eval_natRec_val, eval_natRec_val]; rfl
    | .pi_eta (f := f) _ _ _ _ hf =>
      have hfm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hf hΓ hρ)
      dsimp only [eval, envCons] at hfm ⊢; rw [carrierOf_mkTy] at hfm
      have heta := vFun_vApp_eta hfm
      have hshift : (fun x => vApp (eval td (envCons x ρ) (CicS.shift f)) x) =
          vApp (eval td ρ f) := funext fun x => by rw [eval_shift]
      rw [hshift]; exact heta
    | .sigma_eta _ _ _ _ hp =>
      have hpm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hp hΓ hρ)
      dsimp only [eval] at hpm ⊢; rw [carrierOf_mkTy, mem_vSigma_iff] at hpm
      rcases hpm with ⟨a, b, _, _, hpeq⟩
      rw [hpeq, kFst_kpair, kSnd_kpair]
    | .rec1_eta _ _ _ => rfl
    | .prf_irrel _ hu hv =>
      have hum := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hu hΓ hρ)
      have hvm := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hv hΓ hρ)
      dsimp only [eval] at hum hvm; rw [carrierOf_mkTy, vPrfSet_eq_iff] at hum hvm
      exact hum.2.trans hvm.2.symm
    | .empty_irrel hu _ =>
      have hum := memSem_of_ne (by intro hc; cases hc) (soundness_vmodel td hu hΓ hρ)
      dsimp only [eval] at hum; rw [carrierOf_mkTy] at hum
      exact False.elim (V.not_mem_empty _ hum)
    | .cong_pi (A := A) _ _ hA hB =>
      have hAeq := soundness_defConv td hA hΓ hρ
      have hA_ne := (hA.ne_type1 hΓ).1
      dsimp only [eval]; rw [hAeq]
      apply congrArg (fun X => mkTy X false)
      apply vPi_ext
      intro x hx
      have hxA : V.mem x (carrierOf (eval td ρ A)) := hAeq.symm ▸ hx
      exact congrArg carrierOf (soundness_defConv td hB (wfCtx1_cons hΓ hA_ne) (envOk_cons hρ hxA))
    | .cong_sigma (A := A) _ _ hA hB =>
      have hAeq := soundness_defConv td hA hΓ hρ
      have hA_ne := (hA.ne_type1 hΓ).1
      dsimp only [eval]; rw [hAeq]
      apply congrArg (fun X => mkTy X false)
      apply vSigma_ext
      intro x hx
      have hxA : V.mem x (carrierOf (eval td ρ A)) := hAeq.symm ▸ hx
      exact congrArg carrierOf (soundness_defConv td hB (wfCtx1_cons hΓ hA_ne) (envOk_cons hρ hxA))
    | .cong_rec1 _ hA =>
      dsimp only [eval]; rw [soundness_defConv td hA hΓ hρ]
    | .cong_prf hp =>
      dsimp only [eval]; rw [soundness_defConv td hp hΓ hρ]
    | .cong_app _ _ _ _ hf ha =>
      dsimp only [eval]
      rw [soundness_defConv td hf hΓ hρ, soundness_defConv td ha hΓ hρ]
end

/-! ## Part 4: Theorem 3a (Independence in `CicS` & Strict Non-Conservativity) -/

/-- **Theorem 3a (Part 2a — `CicS` does NOT prove `Empty1 = Empty2`):**
    Soundness in `VModel true` (where `Empty1 ↦ (∅, false)` and `Empty2 ↦ (∅, true)`). -/
theorem cicS_not_proves_empty1_eq_empty2 :
    ¬ ∃ t, HasTypeS1 [] t (.prf emptyEqProp) := by
  rintro ⟨t, ht⟩
  have hm := memSem_of_ne (by intro hc; cases hc)
    (soundness_vmodel true ht wfCtx1_nil (envOk_nil true (fun _ => V.empty)))
  dsimp only [emptyEqProp, eval] at hm
  rw [carrierOf_mkTy, vPrfSet_eq_iff] at hm
  have hne : mkTy (V.empty : W) false ≠ mkTy (V.empty : W) true := by
    intro heq
    have htag := (kpair_inj heq).2
    exact v0_ne_v1 htag
  rw [if_neg hne] at hm
  exact v0_ne_v1 hm.1

/-- **Theorem 3a (Part 2b — `CicS` does NOT refute `Empty1 = Empty2`):**
    Soundness in `VModel false` (where both `Empty1` and `Empty2` map to `(∅, false)`). -/
theorem cicS_not_refutes_empty1_eq_empty2 :
    ¬ ∃ t, HasTypeS1 [] t (CicS.arrow (.prf emptyEqProp) .empty) := by
  rintro ⟨t, ht⟩
  have hm := memSem_of_ne (by intro hc; cases hc)
    (soundness_vmodel false ht wfCtx1_nil (envOk_nil false (fun _ => V.empty)))
  dsimp only [CicS.arrow, emptyEqProp, eval] at hm
  rw [carrierOf_mkTy, mem_vPi_iff] at hm
  rcases hm with ⟨g, hg, _⟩
  have hmem : V.mem v0 (carrierOf (mkTy (vPrfSet
      (letI := Classical.propDecidable; if mkTy (V.empty : W) false = mkTy V.empty false then v1 else v0)) false)) := by
    rw [carrierOf_mkTy, vPrfSet_eq_iff, if_pos rfl]; exact ⟨rfl, rfl⟩
  have hemp := hg v0 hmem
  rw [eval_shift] at hemp; dsimp only [eval] at hemp
  rw [carrierOf_mkTy] at hemp
  exact V.not_mem_empty _ hemp

/-- **Theorem 3a (Strict Non-Conservativity of `CicS → CcttS(Coded)` on Type Equality):**
    1. `CcttS(Coded)` proves `Path (U 0) (fwdS Empty1) (fwdS Empty2)` and
       `ElU (fwdS (prf (Empty1 =_{Type 0} Empty2)))`.
    2. `CicS` (at levels `Prop : Type 0 : Type 1`) neither proves nor refutes
       `Empty1 =_{Type 0} Empty2`. -/
theorem nonConservativity_empty_types :
    (∃ e, CcttS.HasTypeCS [] e (.ElU (TransS.fwdS (.prf emptyEqProp)))) ∧
    (¬ ∃ t, HasTypeS1 [] t (.prf emptyEqProp)) ∧
    (¬ ∃ t, HasTypeS1 [] t (CicS.arrow (.prf emptyEqProp) .empty)) :=
  ⟨ccttS_proves_empty1_eq_empty2,
   cicS_not_proves_empty1_eq_empty2,
   cicS_not_refutes_empty1_eq_empty2⟩

end NonConservativity
end CicCubical

