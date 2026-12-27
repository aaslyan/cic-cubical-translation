/-!
# Core Structural Lemmas for the Classical Kan Cubical-Set Model (Theorem 5)

This module mechanizes the key structural core of the classical Kan cubical-set model
(developed in full in `paper/proofs/consistency-model.md`) directly in Lean 4 with zero
external dependencies:

1. **Cartesian Cube Category `Cube` ($\square$) and Presheaves `Psh` ($\widehat{\square}$):**
   Objects `n : Nat`, morphisms `CubeHom m n := Fin n → Coord m` (projections, diagonals,
   permutations, and endpoint constants `0, 1` — no connections or reversals), presheaves
   `Psh`, representable interval `I`, dependent families `Fam`, sections `Sec`, and uniform
   Cartesian coercion `KanCoe`.
2. **Presheaf Obstruction to `lem` (§5.1):**
   `presheaf_lem_obstruction` proves that the non-fibrant subterminal presheaf `EndpointZero`
   over `I` admits neither a coproduct section `EndpointZero ⊕ NotEndpointZero` nor even a
   boolean presheaf classifier `I → BoolPsh`.
3. **Strict Empty-Type `η_⊥`, Kan Fibrancy, `X1` Locality, & `El` Irrelevance (§5.2.4):**
   `empty_strict_initial`, `empty_sec_strict_eta`, `empty_x1_locality`, and `el_strict_irrel`
   prove that the empty presheaf `EmptyPsh` / `EmptyFam` is strictly initial, uniquely Kan,
   compatible with `X1` subobject pasting, and forces strict judgmental equality of any two
   sections of `ElFam Γ p := record { holds : Path_Bool(p, false) → ⊥ }`.
4. **Cartesian Cube Contraction, Path-Component Constancy, `lem`, & `ac` (§5.2.5–5.2.6):**
   - `kan_inhab_iff_zeroVertex`, `kan_inhab_edge_iff`, and `kan_inhab_restrict_iff` prove
     using **only** Cartesian `coe^{0 ⇝ x_k}` (no connections!) that inhabitation of any Kan
     fibration is strictly invariant under all cube morphisms `f : CubeHom m n`.
   - `kan_base_decomp` and `kan_hprop_bool_classifier` establish the strict presheaf
     splitting `Γ = Γ⁺ ⊔ Γ⁻` and natural boolean classifier `Γ → BoolPsh` (directly
     contrasting with `presheaf_lem_obstruction`).
   - `kan_strictProp_lem` and `kan_hprop_dec_splitting` establish classical `Dec` splitting
     for Kan hProps; `hset_ac` establishes set-level Axiom of Choice for discrete Kan hSets.
5. **Non-Degeneracy of Stratum H in the Same Model (§5.2.7):**
   Explicit Cartesian cubical nerve `BZ : Psh` of the delooping groupoid $\mathbf{B}\mathbb{Z}$
   with `BZ.obj 0 ≃ Unit`, `BZ.obj 1 ≃ Int`, Kan coercion `bz_kanCoe`, and `bz_loop_ne_refl`
   showing there is no 2-cube (path of paths) between `bzLoop` and `bzRefl` — proving
   `η_⊥ + lem + ac` coexists non-degenerately with higher homotopy types (`modelCore_summary`).
-/

namespace CicCubical
namespace ModelCore

/-! ## 1. Cartesian Cube Category `Cube` ($\square$) -/

/-- A coordinate expression in `m` interval variables: `0`, `1`, or `x_i` (`i : Fin m`). -/
inductive Coord (m : Nat) : Type where
  | zero : Coord m
  | one  : Coord m
  | var  : Fin m → Coord m
deriving DecidableEq

/-- A morphism `m → n` in the Cartesian cube category `□` is an `n`-tuple of coordinates
    in `m` variables (closed under projections, diagonals, permutations, and `0`/`1`). -/
abbrev CubeHom (m n : Nat) : Type := Fin n → Coord m

def Coord.eval {m k : Nat} (f : CubeHom k m) : Coord m → Coord k
  | .zero  => .zero
  | .one   => .one
  | .var i => f i

def CubeHom.id (n : Nat) : CubeHom n n := fun i => .var i

def CubeHom.comp {k m n : Nat} (f : CubeHom m n) (g : CubeHom k m) : CubeHom k n :=
  fun i => Coord.eval g (f i)

theorem Coord.eval_id {m : Nat} : ∀ c : Coord m, Coord.eval (CubeHom.id m) c = c
  | .zero  => rfl
  | .one   => rfl
  | .var _ => rfl

theorem Coord.eval_comp {j k m : Nat} (f : CubeHom k m) (g : CubeHom j k) :
    ∀ c : Coord m, Coord.eval g (Coord.eval f c) = Coord.eval (CubeHom.comp f g) c
  | .zero  => rfl
  | .one   => rfl
  | .var _ => rfl

theorem CubeHom.comp_id {m n : Nat} (f : CubeHom m n) :
    CubeHom.comp f (CubeHom.id m) = f :=
  funext fun i => Coord.eval_id (f i)

theorem CubeHom.id_comp {m n : Nat} (f : CubeHom m n) :
    CubeHom.comp (CubeHom.id n) f = f := rfl

theorem CubeHom.comp_assoc {j k m n : Nat}
    (f : CubeHom m n) (g : CubeHom k m) (h : CubeHom j k) :
    CubeHom.comp (CubeHom.comp f g) h = CubeHom.comp f (CubeHom.comp g h) :=
  funext fun i => Coord.eval_comp g h (f i)

/-- Endpoint morphisms `0, 1 : [0] → [1]`. -/
def face0 : CubeHom 0 1 := fun _ => .zero
def face1 : CubeHom 0 1 := fun _ => .one

/-- Substitute `c : Coord n` for the last coordinate (`Fin.last n`) of `[n + 1]`. -/
def substLast {n : Nat} (c : Coord n) : CubeHom n (n + 1) :=
  fun i =>
    if h : i.val < n then .var ⟨i.val, h⟩ else c

/-- Extend `f : CubeHom m n` by keeping the last interval variable fixed (`f × id_I`). -/
def liftCube {m n : Nat} (f : CubeHom m n) : CubeHom (m + 1) (n + 1) :=
  fun i =>
    if h : i.val < n then
      match f ⟨i.val, h⟩ with
      | .zero  => .zero
      | .one   => .one
      | .var j => .var ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else
      .var (Fin.last m)

theorem substLast_liftCube {m n : Nat} (f : CubeHom m n) (c : Coord n) :
    CubeHom.comp (liftCube f) (substLast (Coord.eval f c)) =
    CubeHom.comp (substLast c) f := by
  funext i
  dsimp only [CubeHom.comp, liftCube, substLast]
  by_cases h : i.val < n
  · rw [dif_pos h, dif_pos h]
    dsimp only [Coord.eval]
    cases hf : f ⟨i.val, h⟩ with
    | zero => rfl
    | one => rfl
    | var j =>
      dsimp only [Coord.eval, substLast]
      rw [dif_pos j.isLt]
  · rw [dif_neg h, dif_neg h]
    dsimp only [Coord.eval, substLast, Fin.last]
    rw [dif_neg (Nat.lt_irrefl m)]

/-- All-zero vertex `0⃗ : [0] → [n]` and terminal map `!_n : [n] → [0]`. -/
def zeroVertex (n : Nat) : CubeHom 0 n := fun _ => .zero
def termMap (n : Nat) : CubeHom n 0 := fun i => Fin.elim0 i

/-- Prefix projection `π_k(x₁,…,xₙ) = (x₁,…,xₖ, 0,…,0)` (`k ≤ n`). -/
def piStep (n k : Nat) : CubeHom n n :=
  fun i => if i.val < k then .var i else .zero

/-- Cartesian contraction line `σ_k(x₁,…,xₙ; i) = (x₁,…,x_{k-1}, i, 0,…,0)` (`k < n`). -/
def sigmaStep (n : Nat) (k : Nat) : CubeHom (n + 1) n :=
  fun j =>
    if j.val < k then .var ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else if j.val = k then .var (Fin.last n)
    else .zero

theorem piStep_zero (n : Nat) : piStep n 0 = CubeHom.comp (zeroVertex n) (termMap n) := by
  funext i; rfl

theorem piStep_self (n : Nat) : piStep n n = CubeHom.id n := by
  funext i; dsimp only [piStep, CubeHom.id]; rw [if_pos i.isLt]

theorem sigmaStep_at_zero (n k : Nat) :
    CubeHom.comp (sigmaStep n k) (substLast .zero) = piStep n k := by
  funext j
  dsimp only [CubeHom.comp, sigmaStep, piStep]
  by_cases hlt : j.val < k
  · rw [if_pos hlt, if_pos hlt]
    dsimp only [Coord.eval, substLast]; rw [dif_pos j.isLt]
  · rw [if_neg hlt, if_neg hlt]
    by_cases heq : j.val = k
    · rw [if_pos heq]; dsimp only [Coord.eval, substLast, Fin.last]; rw [dif_neg (Nat.lt_irrefl n)]
    · rw [if_neg heq]; rfl

theorem sigmaStep_at_var (n : Nat) (k : Fin n) :
    CubeHom.comp (sigmaStep n k.val) (substLast (.var k)) = piStep n (k.val + 1) := by
  funext j
  dsimp only [CubeHom.comp, sigmaStep, piStep]
  by_cases hlt : j.val < k.val
  · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
    dsimp only [Coord.eval, substLast]; rw [dif_pos j.isLt]
  · rw [if_neg hlt]
    by_cases heq : j.val = k.val
    · rw [if_pos heq, if_pos (heq ▸ Nat.lt_succ_self k.val)]
      dsimp only [Coord.eval, substLast, Fin.last]; rw [dif_neg (Nat.lt_irrefl n)]
      exact congrArg Coord.var (Fin.ext heq.symm)
    · have hnot : ¬ j.val < k.val + 1 := fun hc =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc)).elim hlt heq
      rw [if_neg heq, if_neg hnot]; rfl

/-- Evaluate a coordinate on a boolean vertex `v : Fin m → Bool`. -/
def Coord.evalBool {m : Nat} (v : Fin m → Bool) : Coord m → Bool
  | .zero  => false
  | .one   => true
  | .var i => v i

def CubeHom.evalVert {m n : Nat} (f : CubeHom m n) (v : Fin m → Bool) : Fin n → Bool :=
  fun i => Coord.evalBool v (f i)

theorem CubeHom.evalVert_id {n : Nat} (v : Fin n → Bool) :
    CubeHom.evalVert (CubeHom.id n) v = v := rfl

theorem CubeHom.evalVert_comp {k m n : Nat} (f : CubeHom m n) (g : CubeHom k m) (v : Fin k → Bool) :
    CubeHom.evalVert (CubeHom.comp f g) v = CubeHom.evalVert f (CubeHom.evalVert g v) := by
  funext i
  dsimp only [CubeHom.evalVert, CubeHom.comp]
  cases f i <;> rfl

/-- Boolean vertex `v : Fin n → Bool` as a 0-cube morphism `[0] → [n]`. -/
def vertHom {n : Nat} (v : Fin n → Bool) : CubeHom 0 n :=
  fun i => if v i then .one else .zero

theorem comp_zeroVertex_eq_vertHom {m n : Nat} (f : CubeHom m n) :
    CubeHom.comp f (zeroVertex m) = vertHom (CubeHom.evalVert f (fun _ => false)) := by
  funext i
  dsimp only [CubeHom.comp, zeroVertex, vertHom, CubeHom.evalVert]
  cases f i <;> rfl

/-- Prefix vertex `(c₁,…,cₖ, 0,…,0)` (`k ≤ n`). -/
def prefixVert {n : Nat} (c : Fin n → Bool) (k : Nat) : Fin n → Bool :=
  fun i => if i.val < k then c i else false

/-- Edge `[1] → [n]` interpolating coordinate `k` from `0` to `c k`. -/
def edgeStep {n : Nat} (c : Fin n → Bool) (k : Fin n) : CubeHom 1 n :=
  fun j =>
    if j.val < k.val then (if c j then .one else .zero)
    else if j.val = k.val then (if c k then .var ⟨0, Nat.zero_lt_one⟩ else .zero)
    else .zero

theorem edgeStep_at_face0 {n : Nat} (c : Fin n → Bool) (k : Fin n) :
    CubeHom.comp (edgeStep c k) face0 = vertHom (prefixVert c k.val) := by
  funext j
  dsimp only [CubeHom.comp, edgeStep, face0, vertHom, prefixVert]
  by_cases hlt : j.val < k.val
  · rw [if_pos hlt, if_pos hlt]; cases c j <;> rfl
  · rw [if_neg hlt, if_neg hlt]
    by_cases heq : j.val = k.val
    · rw [if_pos heq]; cases c k <;> rfl
    · rw [if_neg heq]; rfl

theorem edgeStep_at_face1 {n : Nat} (c : Fin n → Bool) (k : Fin n) :
    CubeHom.comp (edgeStep c k) face1 = vertHom (prefixVert c (k.val + 1)) := by
  funext j
  dsimp only [CubeHom.comp, edgeStep, face1, vertHom, prefixVert]
  by_cases hlt : j.val < k.val
  · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]; cases c j <;> rfl
  · rw [if_neg hlt]
    by_cases heq : j.val = k.val
    · have hjk : j = k := Fin.ext heq
      subst hjk
      rw [if_pos rfl, if_pos (Nat.lt_succ_self j.val)]
      cases c j <;> rfl
    · have hnot : ¬ j.val < k.val + 1 := fun hc =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc)).elim hlt heq
      rw [if_neg heq, if_neg hnot]; rfl

/-! ## 2. Presheaves `Psh`, Families `Fam`, Sections `Sec`, and `KanCoe` -/

/-- A presheaf over the Cartesian cube category `□`. -/
structure Psh : Type 1 where
  obj      : Nat → Type
  map      : ∀ {m n}, CubeHom m n → obj n → obj m
  map_id   : ∀ {n} (x : obj n), map (CubeHom.id n) x = x
  map_comp : ∀ {k m n} (f : CubeHom m n) (g : CubeHom k m) (x : obj n),
      map g (map f x) = map (CubeHom.comp f g) x

/-- Natural transformation between cubical presheaves. -/
structure PshHom (Γ Δ : Psh) : Type where
  app     : ∀ n, Γ.obj n → Δ.obj n
  natural : ∀ {m n} (f : CubeHom m n) (γ : Γ.obj n),
      app m (Γ.map f γ) = Δ.map f (app n γ)

@[ext]
theorem PshHom.ext {Γ Δ : Psh} {u v : PshHom Γ Δ} (h : ∀ n γ, u.app n γ = v.app n γ) : u = v := by
  cases u; cases v; simp only [PshHom.mk.injEq]
  funext n γ; exact h n γ

/-- Terminal presheaf `1`, empty presheaf `∅`, discrete constant presheaf `ConstPsh A`,
    boolean presheaf `BoolPsh`, and representable interval `I = y([1])`. -/
def TermPsh : Psh where
  obj _ := PUnit
  map _ _ := .unit
  map_id _ := rfl
  map_comp _ _ _ := rfl

def EmptyPsh : Psh where
  obj _ := PEmpty
  map _ e := e.elim
  map_id e := e.elim
  map_comp _ _ e := e.elim

def ConstPsh (A : Type) : Psh where
  obj _ := A
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl

abbrev BoolPsh : Psh := ConstPsh Bool

def I : Psh where
  obj n := CubeHom n 1
  map f r := CubeHom.comp r f
  map_id r := CubeHom.comp_id r
  map_comp f g r := CubeHom.comp_assoc r f g

/-- A dependent presheaf (family of types) over a context presheaf `Γ`. -/
structure Fam (Γ : Psh) : Type 1 where
  fib           : ∀ {n}, Γ.obj n → Type
  restrict      : ∀ {m n} (f : CubeHom m n) {γ : Γ.obj n}, fib γ → fib (Γ.map f γ)
  restrict_id   : ∀ {n} {γ : Γ.obj n} (a : fib γ),
      Γ.map_id γ ▸ restrict (CubeHom.id n) a = a
  restrict_comp : ∀ {k m n} (f : CubeHom m n) (g : CubeHom k m) {γ : Γ.obj n} (a : fib γ),
      Γ.map_comp f g γ ▸ restrict g (restrict f a) = restrict (CubeHom.comp f g) a

/-- A dependent section `Γ ⊢ s : A` (natural family of fiber elements). -/
structure Sec (Γ : Psh) (A : Fam Γ) : Type where
  app     : ∀ {n} (γ : Γ.obj n), A.fib γ
  natural : ∀ {m n} (f : CubeHom m n) (γ : Γ.obj n),
      A.restrict f (app γ) = app (Γ.map f γ)

@[ext]
theorem Sec.ext {Γ : Psh} {A : Fam Γ} {u v : Sec Γ A}
    (h : ∀ {n} (γ : Γ.obj n), u.app γ = v.app γ) : u = v := by
  cases u; cases v; simp only [Sec.mk.injEq]
  funext n γ; exact h γ

private theorem eqRec_const {α β : Type} {x y : α} (h : x = y) (b : β) :
    Eq.rec (motive := fun _ _ => β) b h = b := by
  cases h; rfl

/-- Constant family `ConstFam Γ X` over `Γ` from a presheaf `X`. -/
def ConstFam (Γ X : Psh) : Fam Γ where
  fib {n} _ := X.obj n
  restrict {_ _} f {_} x := X.map f x
  restrict_id {_} {_} a := (eqRec_const _ _).trans (X.map_id a)
  restrict_comp {_ _ _} f g {_} a := (eqRec_const _ _).trans (X.map_comp f g a)

/-- Uniform Cartesian Kan coercion structure on a family `A` over `Γ`:
    along any line `γ ∈ Γ([n+1])` and endpoints `r, s : Coord n`, transports
    `A.fib (γ · substLast r) → A.fib (γ · substLast s)` with regularity `coe^{r ⇝ r} = id`. -/
structure KanCoe (Γ : Psh) (A : Fam Γ) : Type where
  coe      : ∀ {n} (γ : Γ.obj (n + 1)) (r s : Coord n),
      A.fib (Γ.map (substLast r) γ) → A.fib (Γ.map (substLast s) γ)
  coe_refl : ∀ {n} (γ : Γ.obj (n + 1)) (r : Coord n) (a : A.fib (Γ.map (substLast r) γ)),
      coe γ r r a = a

/-- Constant family of any discrete set `X` has trivial (identity) Kan coercion. -/
def constDiscKanCoe (Γ : Psh) (X : Type) : KanCoe Γ (ConstFam Γ (ConstPsh X)) where
  coe _ _ _ x := x
  coe_refl _ _ _ := rfl

/-! ## 3. §5.1 Presheaf Obstruction to `lem` -/

/-- Non-fibrant subterminal presheaf `EndpointZero(r) := (r = const_0)` over `I`. -/
def EndpointZero (m : Nat) (r : I.obj m) : Prop :=
  r = fun _ => .zero

/-- Presheaf negation `NotEndpointZero(r) := ∀ g, r ∘ g ≠ const_0` over `I`. -/
def NotEndpointZero (m : Nat) (r : I.obj m) : Prop :=
  ∀ (k : Nat) (g : CubeHom k m), ¬ EndpointZero k (CubeHom.comp r g)

theorem endpointZero_subterminal {m : Nat} {r : I.obj m} (u v : EndpointZero m r) : u = v :=
  rfl

/-- At `r = id_[1]`, NEITHER `EndpointZero` NOR `NotEndpointZero` holds! -/
theorem endpointZero_id_false : ¬ EndpointZero 1 (CubeHom.id 1) := by
  intro h
  have h0 := congrFun h ⟨0, Nat.zero_lt_one⟩
  cases h0

theorem notEndpointZero_id_false : ¬ NotEndpointZero 1 (CubeHom.id 1) := by
  intro h
  exact h 0 face0 rfl

/-- **Proposition 5.2 (Presheaf Obstruction to `lem`):**
    1. `EndpointZero` over `I` is inhabited at `face0`, empty at `face1`, and has NO
       section of `EndpointZero ⊕ NotEndpointZero` over `id_[1]`.
    2. Even a boolean presheaf classifier `b : I → BoolPsh` distinguishing `face0` from
       `face1` cannot exist! -/
theorem presheaf_lem_obstruction :
    EndpointZero 0 face0 ∧
    ¬ EndpointZero 0 face1 ∧
    (EndpointZero 1 (CubeHom.id 1) ∨ NotEndpointZero 1 (CubeHom.id 1) → False) ∧
    (¬ ∃ b : PshHom I BoolPsh, b.app 0 face0 = true ∧ b.app 0 face1 = false) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, Nat.zero_lt_one⟩
    cases h0
  · rintro (h1 | h2)
    · exact endpointZero_id_false h1
    · exact notEndpointZero_id_false h2
  · rintro ⟨b, h0, h1⟩
    have n0 := b.natural face0 (CubeHom.id 1)
    have n1 := b.natural face1 (CubeHom.id 1)
    dsimp only [I, BoolPsh, ConstPsh, CubeHom.id_comp] at n0 n1
    have heq : b.app 0 face0 = b.app 0 face1 := n0.trans n1.symm
    rw [h0, h1] at heq
    cases heq

/-! ## 4. §5.2.4 Strict Empty-Type `η_⊥`, `X1` Locality, and `El` Proof Irrelevance -/

/-- The empty dependent family `⊥` over any context `Γ`. -/
def EmptyFam (Γ : Psh) : Fam Γ where
  fib _ := PEmpty.{1}
  restrict {_ _} _ {_} e := e.elim
  restrict_id {_} {_} e := e.elim
  restrict_comp {_ _ _} _ _ {_} e := e.elim

/-- `EmptyFam` carries a unique uniform Cartesian Kan coercion structure. -/
def emptyFam_kanCoe (Γ : Psh) : KanCoe Γ (EmptyFam Γ) where
  coe {_} _ _ _ e := e.elim
  coe_refl {_} _ _ e := e.elim

theorem emptyFam_kanCoe_unique (Γ : Psh) (K₁ K₂ : KanCoe Γ (EmptyFam Γ)) : K₁ = K₂ := by
  cases K₁; cases K₂; simp only [KanCoe.mk.injEq]
  funext n γ r s e; exact e.elim

/-- **Theorem 5.5(3) (Strict Initiality of `EmptyPsh`):**
    Any morphism `Γ → ∅` forces every fiber `Γ([n])` to be empty, and any two morphisms
    `u, v : Γ → ∅` are strictly equal! -/
theorem empty_strict_initial {Γ : Psh} :
    (PshHom Γ EmptyPsh → ∀ n, Γ.obj n → False) ∧
    (∀ u v : PshHom Γ EmptyPsh, u = v) :=
  ⟨fun u n γ => (u.app n γ).elim,
   fun u _ => PshHom.ext fun n γ => (u.app n γ).elim⟩

/-- **Strict Judgmental `η_⊥` for Sections:**
    Whenever `Γ` admits a section of `EmptyFam Γ`, any two sections of ANY family `A`
    over `Γ` are strictly equal (`t₁ = t₂`); in particular any two sections of `EmptyFam Γ`
    are strictly equal. -/
theorem empty_sec_strict_eta {Γ : Psh} {A : Fam Γ}
    (e : Sec Γ (EmptyFam Γ)) (t₁ t₂ : Sec Γ A) : t₁ = t₂ :=
  Sec.ext fun γ => (e.app γ).elim

/-- A subpresheaf (cofibration `φ ∈ Mono(Γ)` in `cSet_Kan`). -/
structure SubPsh (Γ : Psh) : Type where
  mem    : ∀ {n}, Γ.obj n → Prop
  closed : ∀ {m n} (f : CubeHom m n) {γ : Γ.obj n}, mem γ → mem (Γ.map f γ)

/-- Union `φ₁ ∨ φ₂` of two subpresheaves. -/
def SubPsh.union {Γ : Psh} (φ₁ φ₂ : SubPsh Γ) : SubPsh Γ where
  mem {_} γ := φ₁.mem γ ∨ φ₂.mem γ
  closed {_ _} f {_} h := h.elim (fun h1 => Or.inl (φ₁.closed f h1)) (fun h2 => Or.inr (φ₂.closed f h2))

/-- The context presheaf `Γ.φ` restricted to a cofibration `φ`. -/
def SubPsh.toPsh {Γ : Psh} (φ : SubPsh Γ) : Psh where
  obj n := { γ : Γ.obj n // φ.mem γ }
  map f x := ⟨Γ.map f x.1, φ.closed f x.2⟩
  map_id x := Subtype.ext (Γ.map_id x.1)
  map_comp f g x := Subtype.ext (Γ.map_comp f g x.1)

/-- **Theorem 5.5(4) (Compatibility of `η_⊥` with `X1` Locality):**
    Given empty-type sections over `φ₁` and `φ₂`, there is a unique amalgamated section
    over `φ₁ ∨ φ₂` restricting to both! -/
theorem empty_x1_locality {Γ : Psh} (φ₁ φ₂ : SubPsh Γ)
    (u₁ : PshHom φ₁.toPsh EmptyPsh) (u₂ : PshHom φ₂.toPsh EmptyPsh) :
    ∃ u : PshHom (φ₁.union φ₂).toPsh EmptyPsh,
      ((∀ n γ (h : φ₁.mem γ), u.app n ⟨γ, Or.inl h⟩ = u₁.app n ⟨γ, h⟩) ∧
       (∀ n γ (h : φ₂.mem γ), u.app n ⟨γ, Or.inr h⟩ = u₂.app n ⟨γ, h⟩)) ∧
      (∀ v : PshHom (φ₁.union φ₂).toPsh EmptyPsh, v = u) := by
  refine ⟨⟨fun n x => False.elim (x.2.elim (fun h1 => (u₁.app n ⟨x.1, h1⟩).elim)
                                           (fun h2 => (u₂.app n ⟨x.1, h2⟩).elim)),
           fun f x => False.elim (x.2.elim (fun h1 => (u₁.app _ ⟨x.1, h1⟩).elim)
                                           (fun h2 => (u₂.app _ ⟨x.1, h2⟩).elim))⟩,
          ⟨fun n γ h => (u₁.app n ⟨γ, h⟩).elim, fun n γ h => (u₂.app n ⟨γ, h⟩).elim⟩,
          fun v => PshHom.ext fun n x =>
            False.elim (x.2.elim (fun h1 => (u₁.app n ⟨x.1, h1⟩).elim)
                                 (fun h2 => (u₂.app n ⟨x.1, h2⟩).elim))⟩

/-- Cubical path family `Path_Bool(p, false)` over `Γ` (a 1-cube line in `BoolPsh`
    connecting `p` at `0` to `false` at `1`). -/
def BoolPathFam (Γ : Psh) (p : Sec Γ (ConstFam Γ BoolPsh)) : Fam Γ where
  fib {n} γ := { b : Bool // b = p.app γ ∧ b = false }
  restrict {_ _} f {γ} q := ⟨q.1, (p.natural f γ).symm ▸ q.2.1, q.2.2⟩
  restrict_id {n} {γ} q := by
    apply Subtype.ext
    have h : ∀ {γ' : Γ.obj n} (heq : γ' = γ) (x : { b : Bool // b = p.app γ' ∧ b = false }),
        (heq ▸ x : { b : Bool // b = p.app γ ∧ b = false }).1 = x.1 := by
      intro _ heq x; cases heq; rfl
    exact h (Γ.map_id γ) _
  restrict_comp {k _ _} f g {γ} q := by
    apply Subtype.ext
    have h : ∀ {γ₁ γ₂ : Γ.obj k} (heq : γ₁ = γ₂) (x : { b : Bool // b = p.app γ₁ ∧ b = false }),
        (heq ▸ x : { b : Bool // b = p.app γ₂ ∧ b = false }).1 = x.1 := by
      intro _ _ heq x; cases heq; rfl
    exact h (Γ.map_comp f g γ) _

/-- Derived strict proposition family `ElFam Γ p := record { holds : Path_Bool(p, false) → ⊥ }`. -/
structure ElFib {Γ : Psh} (p : Sec Γ (ConstFam Γ BoolPsh)) {n : Nat} (γ : Γ.obj n) : Type where
  holds : (BoolPathFam Γ p).fib γ → PEmpty.{1}

def ElFam (Γ : Psh) (p : Sec Γ (ConstFam Γ BoolPsh)) : Fam Γ where
  fib γ := ElFib p γ
  restrict {_ _} f {γ} u := ⟨fun q =>
    have hnat : p.app γ = p.app (Γ.map f γ) := p.natural f γ
    u.holds ⟨q.1, q.2.1.trans hnat.symm, q.2.2⟩⟩
  restrict_id {n} {γ} a := by
    cases a with | mk ha =>
    have hEq : ∀ {γ' : Γ.obj n} (h : γ' = γ) (x : ElFib p γ'),
        (h ▸ x : ElFib p γ) = ⟨ha⟩ := by
      intro _ h x; cases h; dsimp only; cases x with | mk hx => congr 1; funext q; exact (hx q).elim
    exact hEq (Γ.map_id γ) _
  restrict_comp {k _ _} f g {γ} a := by
    cases a with | mk ha =>
    have hEq : ∀ {γ₁ γ₂ : Γ.obj k} (h : γ₁ = γ₂) (x : ElFib p γ₁) (y : ElFib p γ₂),
        (h ▸ x : ElFib p γ₂) = y := by
      intro _ _ h x y; cases h; dsimp only; cases x with | mk hx => cases y with | mk hy =>
      congr 1; funext q; exact (hx q).elim
    exact hEq (Γ.map_comp f g γ) _ _

/-- **Theorem 5.5(5) (Derived Strict Judgmental Proof Irrelevance of `El p`):**
    Any two sections `u, v : Sec Γ (ElFam Γ p)` are **strictly equal** (`u = v`)
    in the cubical presheaf model! -/
theorem el_strict_irrel {Γ : Psh} (p : Sec Γ (ConstFam Γ BoolPsh))
    (u v : Sec Γ (ElFam Γ p)) : u = v := by
  apply Sec.ext
  intro n γ
  cases hu : u.app γ with
  | mk hu_holds =>
    cases hv : v.app γ with
    | mk hv_holds =>
      congr 1
      funext q
      exact (hu_holds q).elim

/-! ## 5. §5.2.5–5.2.6 Cartesian Cube Contraction, Path-Component Constancy, `lem`, & `ac` -/

/-- **Lemma 5.6(1) (Cartesian Cube Contraction):**
    Using **only** Cartesian coercion `coe^{0 ⇝ x_k}` (zero connections!), any fiber
    element over the zero vertex `γ · 0⃗ ∈ Γ([0])` lifts to a fiber element over `γ ∈ Γ([n])`! -/
theorem kan_inhab_iff_zeroVertex {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A)
    {n : Nat} (γ : Γ.obj n) :
    Nonempty (A.fib γ) ↔ Nonempty (A.fib (Γ.map (zeroVertex n) γ)) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨A.restrict (zeroVertex n) a⟩
  · rintro ⟨a0⟩
    -- Lift along `π_0 → π_1 → … → π_n = id` by induction on `k ≤ n`
    have hind : ∀ k : Nat, k ≤ n → Nonempty (A.fib (Γ.map (piStep n k) γ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [piStep_zero, ← Γ.map_comp]
        exact ⟨A.restrict (termMap n) a0⟩
      | succ j ih =>
        intro hjle
        have hjlt : j < n := Nat.lt_of_succ_le hjle
        rcases ih (Nat.le_of_lt hjlt) with ⟨aj⟩
        -- Line `γ · σ_j ∈ Γ([n + 1])`
        let line : Γ.obj (n + 1) := Γ.map (sigmaStep n j) γ
        have h0 : Γ.map (substLast .zero) line = Γ.map (piStep n j) γ := by
          dsimp only [line]; rw [Γ.map_comp, sigmaStep_at_zero]
        have h1 : Γ.map (substLast (.var ⟨j, hjlt⟩)) line = Γ.map (piStep n (j + 1)) γ := by
          dsimp only [line]; rw [Γ.map_comp, sigmaStep_at_var n ⟨j, hjlt⟩]
        have aj' : A.fib (Γ.map (substLast .zero) line) := h0.symm ▸ aj
        have aj1 : A.fib (Γ.map (substLast (.var ⟨j, hjlt⟩)) line) :=
          K.coe line .zero (.var ⟨j, hjlt⟩) aj'
        exact ⟨h1 ▸ aj1⟩
    rcases hind n (Nat.le_refl n) with ⟨an⟩
    rw [piStep_self, Γ.map_id] at an
    exact ⟨an⟩

/-- **Lemma 5.6(2) (Edge Invariance):**
    Inhabitation of a Kan fibration is invariant across every 1-cube `α ∈ Γ([1])`. -/
theorem kan_inhab_edge_iff {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A) (α : Γ.obj 1) :
    Nonempty (A.fib (Γ.map face0 α)) ↔ Nonempty (A.fib (Γ.map face1 α)) := by
  have h0 : substLast (n := 0) .zero = face0 := by funext i; rfl
  have h1 : substLast (n := 0) .one = face1 := by funext i; rfl
  constructor
  · rintro ⟨a0⟩
    exact ⟨h1 ▸ K.coe α .zero .one (h0.symm ▸ a0)⟩
  · rintro ⟨a1⟩
    exact ⟨h0 ▸ K.coe α .one .zero (h1.symm ▸ a1)⟩

/-- **Lemma 5.6(3) (Full Cube-Restriction Invariance):**
    For EVERY morphism `f : CubeHom m n` in `□` and every `γ ∈ Γ([n])`,
    `Nonempty (A.fib γ) ↔ Nonempty (A.fib (Γ.map f γ))`! -/
theorem kan_inhab_restrict_iff {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A)
    {m n : Nat} (f : CubeHom m n) (γ : Γ.obj n) :
    Nonempty (A.fib γ) ↔ Nonempty (A.fib (Γ.map f γ)) := by
  rw [kan_inhab_iff_zeroVertex K γ, kan_inhab_iff_zeroVertex K (Γ.map f γ),
      Γ.map_comp, comp_zeroVertex_eq_vertHom]
  let c : Fin n → Bool := CubeHom.evalVert f (fun _ => false)
  have hwalk : ∀ k : Nat, k ≤ n →
      (Nonempty (A.fib (Γ.map (zeroVertex n) γ)) ↔
       Nonempty (A.fib (Γ.map (vertHom (prefixVert c k)) γ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : vertHom (prefixVert c 0) = zeroVertex n := by funext i; rfl
      rw [h0]
    | succ j ih =>
      intro hjle
      have hjlt : j < n := Nat.lt_of_succ_le hjle
      have hprev := ih (Nat.le_of_lt hjlt)
      have hedge := kan_inhab_edge_iff K (Γ.map (edgeStep c ⟨j, hjlt⟩) γ)
      rw [Γ.map_comp, Γ.map_comp, edgeStep_at_face0, edgeStep_at_face1] at hedge
      exact hprev.trans hedge
  have hfin := hwalk n (Nat.le_refl n)
  have hcn : prefixVert c n = c := by
    funext i; dsimp only [prefixVert]; rw [if_pos i.isLt]
  rw [hcn] at hfin
  exact hfin

/-- **Corollary 5.7 (Strict Presheaf Decomposition of the Base):**
    For any Kan fibration `A → Γ`, the inhabited locus `Γ⁺` and empty locus `Γ⁻` are
    both closed under all cube restrictions (hence subpresheaves with `Γ = Γ⁺ ⊔ Γ⁻`). -/
def kanPosSub {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A) : SubPsh Γ where
  mem {_} γ := Nonempty (A.fib γ)
  closed {_ _} f {_} h := (kan_inhab_restrict_iff K f _).mp h

def kanNegSub {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A) : SubPsh Γ where
  mem {_} γ := ¬ Nonempty (A.fib γ)
  closed {_ _} f {_} h h' := h ((kan_inhab_restrict_iff K f _).mpr h')

theorem kan_base_decomp {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A) {n : Nat} (γ : Γ.obj n) :
    ((kanPosSub K).mem γ ∨ (kanNegSub K).mem γ) ∧
    ¬ ((kanPosSub K).mem γ ∧ (kanNegSub K).mem γ) :=
  ⟨Classical.em _, fun ⟨h1, h2⟩ => h2 h1⟩

/-- **Natural Classical Truth Classifier for Every Kan Fibration:**
    Directly contrasting with `presheaf_lem_obstruction`, every Kan fibration `A → Γ`
    induces a **strictly natural** presheaf morphism `Γ → BoolPsh` classifying inhabitation! -/
noncomputable def kan_hprop_bool_classifier {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A) :
    { b : PshHom Γ BoolPsh // ∀ n (γ : Γ.obj n), b.app n γ = true ↔ Nonempty (A.fib γ) } := by
  letI := Classical.propDecidable
  refine ⟨⟨fun _ γ => if Nonempty (A.fib γ) then true else false, ?_⟩, ?_⟩
  · intro m n f γ
    dsimp only [BoolPsh, ConstPsh]
    by_cases h : Nonempty (A.fib γ)
    · rw [if_pos h, if_pos ((kan_inhab_restrict_iff K f γ).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((kan_inhab_restrict_iff K f γ).mpr h'))]
  · intro n γ
    dsimp only
    by_cases h : Nonempty (A.fib γ)
    · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [if_neg h]; exact ⟨(fun hc => by cases hc), fun hc => False.elim (h hc)⟩

/-- Helper for `Eq.rec` over `Sum`. -/
private theorem eqRec_sum {α : Type} {F G : α → Type} {x y : α} (h : x = y) (s : Sum (F x) (G x)) :
    (h ▸ s : Sum (F y) (G y)) =
    match s with | .inl a => .inl (h ▸ a) | .inr b => .inr (h ▸ b) := by
  cases h; cases s <;> rfl

/-- Classical decidability family `DecFam Γ A := A ⊕ (A → ⊥)` over `Γ`. -/
def DecFam (Γ : Psh) (A : Fam Γ) : Fam Γ where
  fib {n} γ := Sum (A.fib γ) (∀ (m : Nat) (f : CubeHom m n), A.fib (Γ.map f γ) → PEmpty.{1})
  restrict {m n} f {γ} s :=
    match s with
    | .inl a => .inl (A.restrict f a)
    | .inr k => .inr fun l g a' => k l (CubeHom.comp f g) (Γ.map_comp f g γ ▸ a')
  restrict_id {n} {γ} s := by
    cases s with
    | inl a =>
      dsimp only
      rw [eqRec_sum (F := fun γ' => A.fib γ')
            (G := fun γ' => ∀ (m : Nat) (f : CubeHom m n), A.fib (Γ.map f γ') → PEmpty.{1}) (Γ.map_id γ)]
      exact congrArg Sum.inl (A.restrict_id a)
    | inr k =>
      dsimp only
      rw [eqRec_sum (F := fun γ' => A.fib γ')
            (G := fun γ' => ∀ (m : Nat) (f : CubeHom m n), A.fib (Γ.map f γ') → PEmpty.{1}) (Γ.map_id γ)]
      dsimp only
      congr 1
      have hFun : ∀ {γ' : Γ.obj n} (h : γ' = γ)
          (k₁ : ∀ (m : Nat) (f : CubeHom m n), A.fib (Γ.map f γ') → PEmpty.{1})
          (k₂ : ∀ (m : Nat) (f : CubeHom m n), A.fib (Γ.map f γ) → PEmpty.{1}),
          (h ▸ k₁ : ∀ (m : Nat) (f : CubeHom m n), A.fib (Γ.map f γ) → PEmpty.{1}) = k₂ := by
        intro _ h k₁ k₂; cases h; dsimp only; funext m g a'; exact (k₂ m g a').elim
      exact hFun (Γ.map_id γ) _ k
  restrict_comp {j m n} f g {γ} s := by
    cases s with
    | inl a =>
      dsimp only
      rw [eqRec_sum (F := fun γ' => A.fib γ')
            (G := fun γ' => ∀ (l : Nat) (p : CubeHom l j), A.fib (Γ.map p γ') → PEmpty.{1}) (Γ.map_comp f g γ)]
      exact congrArg Sum.inl (A.restrict_comp f g a)
    | inr k =>
      dsimp only
      rw [eqRec_sum (F := fun γ' => A.fib γ')
            (G := fun γ' => ∀ (l : Nat) (p : CubeHom l j), A.fib (Γ.map p γ') → PEmpty.{1}) (Γ.map_comp f g γ)]
      dsimp only
      congr 1
      have hFun : ∀ {γ₁ γ₂ : Γ.obj j} (h : γ₁ = γ₂)
          (k₁ : ∀ (l : Nat) (p : CubeHom l j), A.fib (Γ.map p γ₁) → PEmpty.{1})
          (k₂ : ∀ (l : Nat) (p : CubeHom l j), A.fib (Γ.map p γ₂) → PEmpty.{1}),
          (h ▸ k₁ : ∀ (l : Nat) (p : CubeHom l j), A.fib (Γ.map p γ₂) → PEmpty.{1}) = k₂ := by
        intro _ _ h k₁ k₂; cases h; dsimp only; funext l p a'; exact (k₂ l p a').elim
      exact hFun (Γ.map_comp f g γ) _ _

/-- A strict (subsingleton) Kan hProp family: every fiber has at most one element
    (strictly modeling `IsProp` fibers in the discrete/strict-hProp slice). -/
def IsStrictPropFam {Γ : Psh} (P : Fam Γ) : Prop :=
  ∀ {n} {γ : Γ.obj n} (a b : P.fib γ), a = b

/-- **Theorem 5.8 (Mechanized Core of `lem`):**
    Every strict Kan hProp family `P → Γ` admits a **strictly natural** global section
    `lem : Sec Γ (DecFam Γ P)`! -/
noncomputable def kan_strictProp_lem {Γ : Psh} {P : Fam Γ}
    (K : KanCoe Γ P) (hProp : IsStrictPropFam P) : Sec Γ (DecFam Γ P) := by
  letI := Classical.propDecidable
  refine ⟨fun γ =>
    if h : Nonempty (P.fib γ) then .inl (Classical.choice h)
    else .inr (fun _ f a => False.elim (h ((kan_inhab_restrict_iff K f γ).mpr ⟨a⟩))), ?_⟩
  intro m n f γ
  dsimp only
  by_cases h : Nonempty (P.fib γ)
  · have h' : Nonempty (P.fib (Γ.map f γ)) := (kan_inhab_restrict_iff K f γ).mp h
    rw [dif_pos h, dif_pos h']
    dsimp only [DecFam]
    exact congrArg Sum.inl (hProp _ _)
  · have h' : ¬ Nonempty (P.fib (Γ.map f γ)) := fun hc => h ((kan_inhab_restrict_iff K f γ).mpr hc)
    rw [dif_neg h, dif_neg h']
    dsimp only [DecFam]

/-- Propositional truncation family `TruncFam Γ A`: strict subsingleton witnessing
    fiberwise inhabitation of `A`. -/
def TruncFam (Γ : Psh) (A : Fam Γ) : Fam Γ where
  fib {_} γ := PLift (Nonempty (A.fib γ))
  restrict {_ _} f {_} h := ⟨⟨A.restrict f (Classical.choice h.down)⟩⟩
  restrict_id {n} {γ} h := by
    have hEq : ∀ {γ' : Γ.obj n} (heq : γ' = γ) (x : PLift (Nonempty (A.fib γ'))),
        (heq ▸ x : PLift (Nonempty (A.fib γ))) = h := by
      intro _ heq x; cases heq; cases x; cases h; rfl
    exact hEq (Γ.map_id γ) _
  restrict_comp {k _ _} f g {γ} h := by
    have hEq : ∀ {γ₁ γ₂ : Γ.obj k} (heq : γ₁ = γ₂) (x : PLift (Nonempty (A.fib γ₁)))
        (y : PLift (Nonempty (A.fib γ₂))),
        (heq ▸ x : PLift (Nonempty (A.fib γ₂))) = y := by
      intro _ _ heq x y; cases heq; cases x; cases y; rfl
    exact hEq (Γ.map_comp f g γ) _ _

/-- `TruncFam Γ A` is a strict Kan hProp whenever `A` has `KanCoe`! -/
def truncFam_kanCoe {Γ : Psh} {A : Fam Γ} (K : KanCoe Γ A) : KanCoe Γ (TruncFam Γ A) where
  coe γ r s h := ⟨⟨K.coe γ r s (Classical.choice h.down)⟩⟩
  coe_refl _ _ _ := rfl

theorem truncFam_isStrictProp {Γ : Psh} (A : Fam Γ) : IsStrictPropFam (TruncFam Γ A) := by
  intro _ _ a b; cases a; cases b; rfl

/-- **Theorem 5.8 (General Kan hProp `Dec` Splitting on Truncation / Path Components):**
    For ANY Kan fibration `P → Γ` (even non-strictly contractible hProps!), the classical
    `Dec` splitting `Sec Γ (DecFam Γ (TruncFam Γ P))` exists strictly naturally! -/
noncomputable def kan_hprop_dec_splitting {Γ : Psh} {P : Fam Γ} (K : KanCoe Γ P) :
    Sec Γ (DecFam Γ (TruncFam Γ P)) :=
  kan_strictProp_lem (truncFam_kanCoe K) (truncFam_isStrictProp P)

/-- **Theorem 5.9 (Mechanized Core of `ac` for Discrete hSet Families):**
    Over any context `Γ`, for any discrete hSet `A` and discrete family `B : A → Type`,
    fiberwise truncation-inhabitation `∀ a : A, ∥ B a ∥₁` yields a global choice witness
    `∥ ∀ a : A, B a ∥₁` strictly naturally over `Γ`! -/
noncomputable def hset_ac {Γ : Psh} (A : Type) (B : A → Type) :
    Sec Γ (ConstFam Γ (ConstPsh (∀ a : A, PLift (Nonempty (B a))))) →
    Sec Γ (ConstFam Γ (ConstPsh (PLift (Nonempty (∀ a : A, B a))))) :=
  fun h =>
    ⟨fun γ => ⟨⟨fun a => Classical.choice (h.app γ a).down⟩⟩,
     fun _ _ => rfl⟩

/-! ## 6. §5.2.7 Non-Degeneracy Witness: Cubical Delooping `BZ` ($\mathbf{B}\mathbb{Z}$) -/

/-- Normalized $n$-cubes of the cubical nerve of the delooping groupoid `Bℤ`:
    a potential `φ : (Fin n → Bool) → Int` with `φ(0⃗) = 0`.
    - `BZ.obj 0 ≃ Unit` (single basepoint `base`),
    - `BZ.obj 1 ≃ Int` (loops indexed by `k : Int`),
    - `BZ.obj 2` = commutative squares of integers (homotopies between loops!). -/
def BZObj (n : Nat) : Type :=
  { φ : (Fin n → Bool) → Int // φ (fun _ => false) = 0 }

def BZ : Psh where
  obj := BZObj
  map {m n} f φ :=
    ⟨fun v => φ.1 (CubeHom.evalVert f v) - φ.1 (CubeHom.evalVert f (fun _ => false)),
     Int.sub_self _⟩
  map_id {n} φ := by
    apply Subtype.ext
    funext v
    dsimp only [CubeHom.evalVert_id]
    rw [φ.2, Int.sub_zero]
  map_comp {k m n} f g φ := by
    apply Subtype.ext
    funext v
    dsimp only
    rw [CubeHom.evalVert_comp, CubeHom.evalVert_comp]
    omega

/-- The unique basepoint (0-cube) of `BZ`. -/
def bzBase : BZ.obj 0 := ⟨fun _ => 0, rfl⟩

theorem bzObj0_unique (x : BZ.obj 0) : x = bzBase := by
  apply Subtype.ext
  funext v
  have hv : v = fun _ => false := funext fun i => Fin.elim0 i
  rw [hv, x.2]; rfl

/-- The `k`-winding loop (1-cube) in `BZ` for any integer `k : Int`. -/
def bzLoopOf (k : Int) : BZ.obj 1 :=
  ⟨fun v => if v ⟨0, Nat.zero_lt_one⟩ then k else 0, rfl⟩

def bzRefl : BZ.obj 1 := bzLoopOf 0
def bzLoop : BZ.obj 1 := bzLoopOf 1

/-- Extracting the integer winding number of any 1-cube in `BZ`. -/
def bzWinding (p : BZ.obj 1) : Int := p.1 (fun _ => true)

theorem bzWinding_loopOf (k : Int) : bzWinding (bzLoopOf k) = k := rfl

/-- The 4 face inclusions `[1] → [2]` (left, right, bottom, top) of a 2-cube. -/
def sqBottom : CubeHom 1 2 := fun j => if j.val = 0 then .var ⟨0, Nat.zero_lt_one⟩ else .zero
def sqTop    : CubeHom 1 2 := fun j => if j.val = 0 then .var ⟨0, Nat.zero_lt_one⟩ else .one
def sqLeft   : CubeHom 1 2 := fun j => if j.val = 0 then .zero else .var ⟨0, Nat.zero_lt_one⟩
def sqRight  : CubeHom 1 2 := fun j => if j.val = 0 then .one  else .var ⟨0, Nat.zero_lt_one⟩

/-- A cubical 2-path (path between loops `p` and `q` in `BZ`) is a 2-cube `sq ∈ BZ([2])`
    whose bottom is `p`, top is `q`, and left/right walls are constant `bzRefl`. -/
structure BZPath2 (p q : BZ.obj 1) : Type where
  sq     : BZ.obj 2
  bottom : BZ.map sqBottom sq = p
  top    : BZ.map sqTop sq = q
  left   : BZ.map sqLeft sq = bzRefl
  right  : BZ.map sqRight sq = bzRefl

/-- Any 2-path `BZPath2 p q` forces `bzWinding p = bzWinding q`! -/
theorem bzPath2_winding_eq {p q : BZ.obj 1} (h : BZPath2 p q) :
    bzWinding p = bzWinding q := by
  have hb := congrArg (fun x => x.1 (fun _ => true)) h.bottom
  have ht := congrArg (fun x => x.1 (fun _ => true)) h.top
  have hl := congrArg (fun x => x.1 (fun _ => true)) h.left
  have hr := congrArg (fun x => x.1 (fun _ => true)) h.right
  dsimp only [BZ, bzRefl, bzLoopOf] at hb ht hl hr
  -- Identify the 4 corner evaluations of `sq.1`
  let v00 : Fin 2 → Bool := fun _ => false
  let v10 : Fin 2 → Bool := fun j => if j.val = 0 then true else false
  let v01 : Fin 2 → Bool := fun j => if j.val = 0 then false else true
  let v11 : Fin 2 → Bool := fun _ => true
  have eb1 : CubeHom.evalVert sqBottom (fun _ => true) = v10 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have eb0 : CubeHom.evalVert sqBottom (fun _ => false) = v00 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have et1 : CubeHom.evalVert sqTop (fun _ => true) = v11 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have et0 : CubeHom.evalVert sqTop (fun _ => false) = v01 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have el1 : CubeHom.evalVert sqLeft (fun _ => true) = v01 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have el0 : CubeHom.evalVert sqLeft (fun _ => false) = v00 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have er1 : CubeHom.evalVert sqRight (fun _ => true) = v11 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have er0 : CubeHom.evalVert sqRight (fun _ => false) = v10 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [eb1, eb0] at hb
  rw [et1, et0] at ht
  rw [el1, el0] at hl
  rw [er1, er0] at hr
  dsimp only [bzWinding]
  omega

/-- **Theorem 5.2.7 (Non-Degeneracy of Stratum H in `cSet`):**
    In the exact same Cartesian cubical presheaf model, `BZ` is a Kan object (`bz_kanCoe`)
    with a single basepoint (`bzObj0_unique`) and a genuinely non-trivial loop:
    there is NO 2-cube homotopy `BZPath2 bzLoop bzRefl`! -/
def bz_kanCoe (Γ : Psh) : KanCoe Γ (ConstFam Γ BZ) where
  coe _ _ _ x := x
  coe_refl _ _ _ := rfl

theorem bz_loop_ne_refl : ¬ Nonempty (BZPath2 bzLoop bzRefl) := by
  rintro ⟨h⟩
  have hw := bzPath2_winding_eq h
  dsimp only [bzWinding, bzLoop, bzRefl, bzLoopOf] at hw
  cases hw

/-! ## 7. Combined Theorem 5 Structural Summary -/

/-- **Theorem 5 Core Summary (`modelCore_summary`):**
    Inside the Cartesian cubical presheaf category `Psh` ($\widehat{\square}$):
    1. Non-fibrant subterminal presheaves refute `lem` (`presheaf_lem_obstruction`),
    2. `EmptyPsh` is strictly initial, uniquely Kan, compatible with `X1`, and makes `El p`
       strictly judgmentally proof-irrelevant (`empty_strict_initial`, `el_strict_irrel`),
    3. Every Kan fibration has restriction-invariant inhabitation and a natural boolean
       classifier (`kan_hprop_bool_classifier`), validating `lem` (`kan_strictProp_lem`,
       `kan_hprop_dec_splitting`) and `ac` (`hset_ac`), and
    4. Higher 1-types (`BZ`) remain strictly non-degenerate (`bz_loop_ne_refl`) in the
       exact same model. -/
theorem modelCore_summary :
    (¬ ∃ b : PshHom I BoolPsh, b.app 0 face0 = true ∧ b.app 0 face1 = false) ∧
    (∀ Γ : Psh, ∀ u v : PshHom Γ EmptyPsh, u = v) ∧
    (∀ Γ : Psh, ∀ p : Sec Γ (ConstFam Γ BoolPsh), ∀ u v : Sec Γ (ElFam Γ p), u = v) ∧
    (∀ (Γ : Psh) (A : Fam Γ), KanCoe Γ A →
      ∃ b : PshHom Γ BoolPsh, ∀ n (γ : Γ.obj n), b.app n γ = true ↔ Nonempty (A.fib γ)) ∧
    (∀ (Γ : Psh) (P : Fam Γ), KanCoe Γ P →
      IsStrictPropFam P → Nonempty (Sec Γ (DecFam Γ P))) ∧
    (¬ Nonempty (BZPath2 bzLoop bzRefl)) :=
  ⟨presheaf_lem_obstruction.2.2.2,
   fun _ => empty_strict_initial.2,
   fun _ p => el_strict_irrel p,
   fun _ _ K => let ⟨b, hb⟩ := kan_hprop_bool_classifier K; ⟨b, hb⟩,
   fun _ _ K hP => ⟨kan_strictProp_lem K hP⟩,
   bz_loop_ne_refl⟩

end ModelCore
end CicCubical
