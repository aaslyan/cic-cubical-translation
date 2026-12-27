# Research Paper Blueprint

## Working Title

**Separating Logic, Set Theory, and Homotopy: Sound, Stratified, and Bidirectional Translation Between Lean 4 (CIC) and Cartesian Cubical Type Theory**

*(Shorter conference variant: **Logic vs. Set Theory in Proof Translation: Stratified Bidirectional Interoperability Between CIC and Cartesian Cubical Type Theory**)*

## Target Venues

- **Primary:** POPL, LICS, or CPP (Certified Programs and Proofs) — strong fit for formal metatheory + Lean 4 mechanization + concrete relevance to real proof-assistant ecosystems.
- **Journal / Long Version:** JFP (Journal of Functional Programming) or LMCS (Logical Methods in Computer Science).

---

## 1. Abstract (Draft)

Translating machine-checked proofs across incompatible proof assistants requires reconciling fundamentally different foundations. Recently, empirical translation of large libraries from Lean 4 (a Calculus of Inductive Constructions with impredicative proof-irrelevant `Prop`, quotients, and global choice) into AnTT (a predicative Cartesian Cubical Type Theory with strict empty-type $\eta$, higher inductive types, and opt-in classical axioms `lem` and `ac`) has demonstrated that hundreds of thousands of proof terms can be rechecked across kernels. Yet the metatheory of this translation remains unproved: the two systems are not foundationally equivalent, existing encodings collapse distinctions Lean leaves open, the elimination of global Hilbert choice (`eps`) over set choice (`ac`) rests on an unchecked informal argument, no published model establishes the consistency of Cartesian Cubical Type Theory with `η_⊥`, `lem`, and `ac`, and translation works only in one direction.

We show that these obstructions vanish once **logic**, **set theory**, and **homotopy** are explicitly separated into three strata ($\mathcal{L}$, $\mathcal{S}$, $\mathcal{H}$). We formalize core calculi $\mathsf{CIC}_0$ (modeling Lean 4) and $\mathsf{CCTT}_0$ (modeling AnTT) and establish six results:

1. **Exact bidirectional equivalence on $\mathcal{L}$:** on dependent logic over algebraic/decidable types with strict propositions (`Prop` $\leftrightarrow$ `Ω`), $\mathsf{CIC}_{\mathcal{L}}$ and $\mathsf{CCTT}_{\mathcal{L}}$ are soundly, faithfully, and conservatively inter-translatable without iterative sets or choice.
2. **Soundness of set-theoretic embedding on $\mathcal{S}$:** extending forward translation via `Ω` and Aczel iterative-set codes (`Coded`) is type- and conversion-preserving for $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$, pinpointing the exact places where path-lifting casts replace definitional reductions (`Acc.rec`, non-closed `J`).
3. **Exact conservativity boundary:** the `Coded` universe is provably **non-conservative** on statements comparing types (we exhibit explicit witnesses, including equality of any two empty types in `U`), but **conservative** on type-equality-free statements.
4. **Formal $\varepsilon$-elimination:** global universe-polymorphic Hilbert choice (`eps`) is provably conservative over set-level `ac + lem` for every theorem not mentioning `eps` in finite-level derivations whose parameterless inductives do not mention `eps`—and we exhibit a counterexample when that side condition fails.
5. **Relative consistency of $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac}$:** we construct a classical Kan cubical-set model in $\mathsf{ZFC}$ with Grothendieck universes, explaining precisely why constructive presheaf models refute `lem` while the classical fibrant interpretation validates `η_⊥`, `lem`, and `ac` without collapsing higher homotopy types.
6. **Reverse hSet translation and strict separation of $\mathcal{H}$:** the $(\mathcal{L} + \mathcal{S}_{\mathrm{hSet}})$ fragment of $\mathsf{CCTT}_0$ translates soundly back into $\mathsf{CIC}_0$, while full $\mathsf{CCTT}_0$ (containing $S^1$ / univalence) strictly cannot embed into $\mathsf{CIC}_0$ preserving propositional equality as `Eq`.

We mechanize the core syntactic calculi, stratified translations, non-conservativity witnesses, and $\varepsilon$-elimination in Lean 4, and validate bidirectional proof transport with a prototype tool on pure-logic and elementary-mathematics benchmarks.

---

## 2. Exact Source and Target Systems

### 2.1 Source System: $\mathsf{CIC}_0$ (Idealized Lean 4 Kernel)
- **Sorts:** impredicative, definitionally proof-irrelevant $\mathsf{Prop} : \mathsf{Type}_0$; predicative universe hierarchy $\mathsf{Type}_u : \mathsf{Type}_{u+1}$ with universe polymorphism.
- **Type formers:** dependent products $\Pi (x : A). B$, inductive families with strict positivity and large elimination from $\mathsf{Prop}$ restricted to syntactic subsingletons (`Empty`, `Unit`, `Eq`, `Acc`).
- **Equality:** `Eq : {α : Sort u} → α → α → Prop`. Because `Eq` lives in proof-irrelevant `Prop`, **UIP / Axiom K holds uniformly for every type**—making every `Type u` behave as a 0-truncated set with respect to `Eq`.
- **Standard Lean 4 axioms:**
  - `propext : {a b : Prop} → (a ↔ b) → a = b`
  - `Quot.sound` (with definitional computation `Quot.lift f h (Quot.mk r a) ≡ f a`)
  - `Classical.choice : {α : Sort u} → Nonempty α → α`

### 2.2 Target System: $\mathsf{CCTT}_0$ (Idealized AnTT Kernel, after Sterling 2021)
Grounded directly in AnTT's documented rules (`antt/docs/kernel/theory.md`, `coded/src/Prop.antt`, `coded/src/Choice.antt`):
- **Logical framework:** interval judgment $\mathbb{I}$ ($0, 1 : \mathbb{I}$), cofibration judgment $\mathbb{F}$ (`=`, `∧`, `∨`, `⊥`, `⊤`), partial elements $\{\varphi\}J$, extension types $\{J \mid \varphi \hookrightarrow a\}$, $\mathbb{F}$-locality (`X1`).
- **Types (`tp_ℓ`):** predicative hierarchy `Type ℓ`, $\Pi$ with $\eta$, $n$-ary `record` with $\eta$, **$\eta$ for empty unindexed `data` types** (every two terms of `⊥` are judgmentally equal), path/extension types (`≡`), Kan operations (`coe`, `hcom`, `com`), `V`-types & formal composites (computing univalence), indexed and higher inductive `data` types (including propositional truncation `∥ A ∥₁` and set quotients).
- **Opt-in classical axioms:**
  - `lem : {A : Type ℓ} → IsProp A → Dec A`
  - `ac` (axiom of choice for hSets: `IsSet A`, `IsSet (B a)`).
- **Derived Lean-encoding layer (`coded`):**
  - `Ω : Type 0 := Bool`, `El (p : Ω) := record { holds : (p ≡ false) → ⊥ }` (judgmental proof irrelevance follows from record-$\eta$ + function-$\eta$ + $\eta_\bot$!).
  - `⟪ A ⟫ : Ω := truth (lem ∥ A ∥₁ squash₁)`, `Prf P := El ⟪ P ⟫`, `propext` provable from `bool_ext`.
  - Aczel iterative-set universe $V_\ell$ and `Coded α` (embedding $\alpha \hookrightarrow V_\ell$, witnessing `IsSet α`).
  - Global choice axiom `eps {ℓ} : (α : Type ℓ) → Coded α → ∥ α ∥₁ → α`, with `eps_exists : ∥ Eps {ℓ} ∥₁` proved from `ac + lem`.

---

## 3. The Three-Stratum Architecture ($\mathcal{L} / \mathcal{S} / \mathcal{H}$)

```
                    Lean 4 (CIC)                            AnTT (Cartesian Cubical)
        +----------------------------------+    +----------------------------------------------+
        |                                  |    |  Stratum H: Higher Homotopy Types            |
        |   (no native counterpart;        |    |  (S^1, higher HITs, univalent Type l,        |
        |    UIP holds for all Eq)         |    |   non-trivial Path; ¬UIP)                    |
        +----------------------------------+    +----------------------------------------------+
        |  Stratum S: Classical Set Theory |<-->|  Stratum S_hSet: Set Subuniverse             |
        |  All Type u (implicit hSets),    |    |  IsSet / Coded a -> V_l, 0-truncated HIT     |
        |  Quot, Classical.choice (eps)    |    |  quotients, ac (set choice), eps (eliminable)|
        +----------------------------------+    +----------------------------------------------+
        |  Stratum L: Pure Dependent Logic |<==>|  Stratum L: Pure Dependent Logic             |
        |  Pi, Sigma, W/algebraic types,   |    |  Pi, Record, W/algebraic types (hSets via    |
        |  Prop (irrelevant), Eq, (lem)    |    |  Hedberg), Omega / El (irrelevant via eta_0) |
        +----------------------------------+    +----------------------------------------------+
```

**Why this separation resolves every paradox at once:**
1. **Logic ($\mathcal{L}$) needs NO set theory:** algebraic data types (`Nat`, `Bool`, `List`, finite trees, W-types) have decidable equality, hence are provably hSets by Hedberg's theorem. Translating $\mathcal{L}$ requires neither `Coded`, nor $V_\ell$, nor `ac`, nor `eps`.
2. **Set Theory ($\mathcal{S}$) is where `U` / `Coded` and `ac` vs. `eps` live:** isolating $\mathcal{S}$ exposes the *exact* difference between Lean's implicit-set universe and AnTT's explicit `Coded` subuniverse—making both the non-conservativity on type equality and the $\varepsilon$-elimination theorem transparent.
3. **Homotopy ($\mathcal{H}$) explains why full equivalence is impossible**—and immediately defines the largest fragment ($\mathcal{L} + \mathcal{S}_{\mathrm{hSet}}$) that translates cleanly back from AnTT to Lean 4.

---

## 4. The Six Headline Theorems

### Theorem 1 — Bidirectional Soundness & Conservativity on Stratum $\mathcal{L}$
Define syntactic translations
$$\llbracket - \rrbracket_\to : \mathsf{CIC}_{\mathcal{L}} \to \mathsf{CCTT}_{\mathcal{L}} \qquad\text{and}\qquad \llbracket - \rrbracket_\leftarrow : \mathsf{CCTT}_{\mathcal{L}} \to \mathsf{CIC}_{\mathcal{L}}.$$
- **1a (Forward Soundness):** $\Gamma \vdash_{\mathsf{CIC}_{\mathcal{L}}} t : A \implies \llbracket \Gamma \rrbracket_\to \vdash_{\mathsf{CCTT}_{\mathcal{L}}} \llbracket t \rrbracket_\to : \llbracket A \rrbracket_\to$, and $\Gamma \vdash t \equiv_{\beta\eta\iota} u : A \implies \llbracket \Gamma \rrbracket_\to \vdash \llbracket t \rrbracket_\to \equiv \llbracket u \rrbracket_\to : \llbracket A \rrbracket_\to$ (with propositional path casts only where `Eq.rec` / `Acc.rec` lacks definitional $\iota$-reduction).
- **1b (Reverse Soundness):** $\Delta \vdash_{\mathsf{CCTT}_{\mathcal{L}}} e : B \implies \llbracket \Delta \rrbracket_\leftarrow \vdash_{\mathsf{CIC}_{\mathcal{L}}} \llbracket e \rrbracket_\leftarrow : \llbracket B \rrbracket_\leftarrow$ (collapsing `Path` on $\mathcal{L}$-types to `Eq`, `coe`/`hcom` to `Eq.rec`, and `Ω`/`El` to `Prop`).
- **1c (Logical Conservativity):** For every closed $\mathcal{L}$-proposition $\varphi$ in $\mathsf{CIC}_{\mathcal{L}}$,
  $$\vdash_{\mathsf{CIC}_{\mathcal{L}}} \varphi \iff \vdash_{\mathsf{CCTT}_{\mathcal{L}}} \llbracket \varphi \rrbracket_\to,$$
  and symmetrically for every closed $\mathcal{L}$-proposition $\psi$ in $\mathsf{CCTT}_{\mathcal{L}}$,
  $$\vdash_{\mathsf{CCTT}_{\mathcal{L}}} \psi \iff \vdash_{\mathsf{CIC}_{\mathcal{L}}} \llbracket \psi \rrbracket_\leftarrow.$$
  *(Both intuitionistically with decidable equality and classically with `lem` on both sides.)*

### Theorem 2 — Soundness of the Set-Theoretic Forward Translation ($\mathsf{CIC}_{\mathcal{L}+\mathcal{S}} \to \mathsf{CCTT} + \eta_\bot + \mathsf{lem} + \mathsf{eps}$)
Extend $\llbracket - \rrbracket_\to$ to $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$ (`propext`, `Quot`, `Classical.choice`) by translating each $\alpha : \mathsf{Type}_u$ to a pair $(\llbracket \alpha \rrbracket, c_\alpha : \mathsf{Coded}\ \llbracket \alpha \rrbracket)$ in $U_u$, `Prop` to $\Omega$, proofs to `El`, `Quot` to 0-truncated HIT quotients equipped with iterative-set codes, and `Classical.choice` to `eps.pick`.
- **Statement:** Every well-typed derivation in $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$ translates to a well-typed derivation in $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{eps}$.
- **Exact cast characterization:** Identify the minimal set of non-definitional conversion steps (`Eq.rec` on open proofs, `Acc.rec`, `Quot.rec` computation where HIT $\beta$ is propositional/path-valued) and prove that inserting path-transports along conversion traces preserves typing.

### Theorem 3 — Non-Conservativity on Type Equality & Conservativity Boundary on $\mathcal{S}$
- **3a (Strict Non-Conservativity on `U`):** Let $\mathsf{Empty}_1, \mathsf{Empty}_2 : \mathsf{Type}_0$ be two distinct empty inductive types in $\mathsf{CIC}$.
  1. $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}} \nvdash \mathsf{Empty}_1 =_{\mathsf{Type}_0} \mathsf{Empty}_2$ and $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}} \nvdash \mathsf{Empty}_1 \neq_{\mathsf{Type}_0} \mathsf{Empty}_2$ (independence via standard set-theoretic / intensional models with tagged empty sets vs. extensional models).
  2. In the iterative-set encoding $U_0$, $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac} \vdash \llbracket \mathsf{Empty}_1 \rrbracket_{U_0} \equiv_{U_0} \llbracket \mathsf{Empty}_2 \rrbracket_{U_0}$ (since both inject into $\emptyset \in V_0$, and `U`-equality is extensional on codes).
  3. Similarly, `Prod` / `PProd` / `Subtype` identifications hold in the translated system that are independent of $\mathsf{CIC}$.
- **3b (Conservativity on Type-Equality-Free / $\mathcal{L}$-Statements):** For any statement $\varphi$ in the first-order / algebraic fragment (no `Eq` at `Type u`, no `HEq` over uncoded types, no direct reference to `Coded`), $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac} + \mathsf{eps} \vdash \llbracket \varphi \rrbracket_\to$ implies $\varphi$ holds in every Grothendieck-universe set model of $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$ (and syntactically provable in $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$ via the reverse hSet translation of Theorem 6 when the proof stays in $\mathcal{L} + \mathcal{S}_{\mathrm{hSet}}$).

### Theorem 4 — Formal $\varepsilon$-Elimination (`eps` Conservative Over `ac + lem`)
Let $\mathcal{T} := \mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac}$, and let $\mathcal{T}[\mathsf{eps}]$ add the universe-polymorphic constant `eps {ℓ} : Eps {ℓ}`.
- **4a (Elimination Theorem):** Suppose $\Gamma \vdash_{\mathcal{T}[\mathsf{eps}]} t : \varphi$ where:
  1. `eps` does not occur in $\Gamma$ or $\varphi$,
  2. no parameterless inductive declaration in the signature mentions `eps`,
  3. the derivation instantiates `eps` at finitely many concrete or schematic universe levels $\ell_1, \dots, \ell_k$, and
  4. $\varphi$ is a proposition (`IsProp φ`, e.g., `El p`).
  Then $\Gamma \vdash_{\mathcal{T}} t' : \varphi$.
  - *Proof mechanism:* Abstract the finitely many level instances $(e_1 : \mathsf{Eps}\{\ell_1\}, \dots, e_k : \mathsf{Eps}\{\ell_k\})$ into the context, obtaining $\Gamma, e_1, \dots, e_k \vdash_{\mathcal{T}} \hat{t} : \varphi$, then iteratively eliminate each `eps_exists {ℓ_i} : ∥ Eps {ℓ_i} ∥₁` using `∥∥₁_elim` into the hProp $\varphi$.
- **4b (Sharpness / Counterexample):** Exhibit a minimal parameterless inductive `data Bad : Type 0` whose constructor references `eps`, demonstrating why condition (2) is necessary (universe/context abstraction cannot lift a global inductive declaration into a local variable without changing its type identity).

### Theorem 5 — Relative Consistency of $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac}$
Work in $\mathsf{ZFC}$ + a countable chain of Grothendieck universes $\mathcal{U}_0 \in \mathcal{U}_1 \in \dots$.
- **5a (Why constructive presheaf models refute `lem`):** Give the crisp counterexample in constructive/presheaf Cartesian cubical sets showing how an un-fibrant or global-section reading of `lem` conflicts with non-trivial cubical structure (clarifying the remark in `antt/docs/overview.md`).
- **5b (Classical Kan Cubical-Set Model):** Construct a CwF / model of $\mathsf{CCTT}_0$ over classical Cartesian cubical sets (after Angiuli–Brunerie–Coquand–Favonia–Harper–Licata, Kapulkin–Lumsdaine, Awodey) where:
  - Types at level $\ell$ are classical Kan fibrations of size $\mathcal{U}_\ell$,
  - Empty unindexed data types are interpreted by the **strictly initial presheaf** $\emptyset$, validating judgmental $\eta_\bot$ (every map out of or into $\emptyset$ in an empty fiber is uniquely determined),
  - Cofibration locality (`X1`) holds via classical subobject pasting of monomorphisms,
  - `lem` holds because in classical $\mathsf{ZFC}$ every hProp Kan fibration (each fiber contractible or empty, uniformly over connected components of the base) splits classically into `yes` or `no` over the decidable truth of inhabitation,
  - `ac` holds on 0-truncated (discrete / hSet) Kan fibrations directly from ZFC's Axiom of Choice,
  - Univalent $V$-types and higher inductive types ($S^1$, propositional truncation, set quotients) remain valid and non-degenerate ($\pi_1(S^1) \cong \mathbb{Z}$).
- **Corollary:** $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac}$ (and hence by Theorem 4, $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac} + \mathsf{eps}$) is **consistent relative to $\mathsf{ZFC}$ + Grothendieck universes**: there is no closed proof of $\bot$.

### Theorem 6 — Reverse Translation on $(\mathcal{L} + \mathcal{S}_{\mathrm{hSet}})$ and Strict Separation of $\mathcal{H}$
- **6a (Reverse hSet Soundness):** Define the hSet-guarded fragment $\mathsf{CCTT}_{\mathcal{L}+\mathcal{S}_{\mathrm{hSet}}}$ (types carrying `IsProp` or `IsSet` witnesses, `Ω`/`El`, 0-truncated HIT quotients, `lem`, `ac`, and path operations on hSets). Define $\llbracket - \rrbracket_\leftarrow : \mathsf{CCTT}_{\mathcal{L}+\mathcal{S}_{\mathrm{hSet}}} \to \mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$ mapping:
  - `Path A a b` $\mapsto$ `Eq ⟦A⟧ ⟦a⟧ ⟦b⟧` (valid because `IsSet A` forces path-irrelevance matching `Eq` in `Prop`!),
  - `coe` / `hcom` / `com` on hSets $\mapsto$ `Eq.rec` transport (coherence holds trivially by UIP in `Prop`),
  - `Ω` / `El` $\mapsto$ `Prop` / proof terms,
  - `∥ A ∥₁` $\mapsto$ `Nonempty ⟦A⟧`,
  - 0-truncated HIT quotients $\mapsto$ `Quot`,
  - `lem` $\mapsto$ `Classical.em`, `ac` $\mapsto$ `Classical.choice`.
  Prove soundness: $\Delta \vdash_{\mathsf{CCTT}_{\mathcal{L}+\mathcal{S}_{\mathrm{hSet}}}} e : B \implies \llbracket \Delta \rrbracket_\leftarrow \vdash_{\mathsf{CIC}_{\mathcal{L}+\mathcal{S}}} \llbracket e \rrbracket_\leftarrow : \llbracket B \rrbracket_\leftarrow$.
- **6b (Strict Separation of $\mathcal{H}$):** Prove there is **no** equality-preserving translation $\Phi : \mathsf{CCTT}_0 \to \mathsf{CIC}_{\mathcal{L}+\mathcal{S}}$ such that $\Phi(\mathsf{Path}_A(a,b)) = \mathsf{Eq}_{\Phi(A)}(\Phi(a),\Phi(b))$ and $\Phi(S^1)$ preserves loop non-triviality, because $\mathsf{CIC}_{\mathcal{L}+\mathcal{S}} \vdash \forall (A : \mathsf{Type}_u)(x : A)(p : x = x),\, p = \mathsf{rfl}$ whereas $\mathsf{CCTT}_0 \vdash \neg(\mathsf{loop} \equiv \mathsf{refl})$.

---

## 5. Planned Paper Section Outline (~18–22 pages, ACM/LIPICS style)

1. **Introduction (2.5 pp):** Motivation (cross-prover proof reuse, empirical Lean 4 $\to$ AnTT scale vs. open metatheoretic gaps), the central insight (separating Logic $\mathcal{L}$, Set Theory $\mathcal{S}$, and Homotopy $\mathcal{H}$), summary of contributions & mechanized artifacts.
2. **Core Calculi $\mathsf{CIC}_0$ and $\mathsf{CCTT}_0$ (3 pp):** Crisp formal presentations of both kernels, highlighting the exact mismatches (`Prop` vs. `Ω`+`η_⊥`, `Eq`+UIP vs. `Path`, `Quot` vs. HITs, `Classical.choice` vs. `ac`/`eps`).
3. **Stratum $\mathcal{L}$: Bidirectional Equivalence of Pure Dependent Logic (3 pp):** Translations $\llbracket-\rrbracket_\to$ and $\llbracket-\rrbracket_\leftarrow$, Hedberg-hSet collapse, Theorem 1 (soundness + conservativity), Lean 4 mechanization summary.
4. **Stratum $\mathcal{S}$: Set-Theoretic Translation, Non-Conservativity, and $\varepsilon$-Elimination (3.5 pp):** Iterative sets `Coded`, Theorem 2 (forward soundness + cast trace), Theorem 3 (empty-type non-conservativity counterexample + conservativity boundary), Theorem 4 (formal $\varepsilon$-elimination + sharpness counterexample).
5. **Relative Consistency via Classical Kan Cubical Sets (3 pp):** Why presheaf models fail `lem`, classical Kan cubical-set model validating $\eta_\bot + \mathsf{lem} + \mathsf{ac}$ alongside $V$-types and HITs, Theorem 5.
6. **Stratum $\mathcal{H}$ and Reverse Translation (2.5 pp):** Theorem 6a (sound reverse translation of $\mathcal{L} + \mathcal{S}_{\mathrm{hSet}} \to \mathsf{CIC}$), Theorem 6b (impossibility of native $\mathcal{H} \to \mathsf{CIC}$ preserving `Eq`), practical implication for bidirectional proof transport.
7. **Mechanization & Prototype Evaluation (2 pp):** Lean 4 mechanization metrics (0 `sorry`, standard axioms only) + prototype bidirectional translator tested on public pure-logic / elementary-mathematics benchmarks (e.g., Peano/integer arithmetic, list/tree induction, finite-set pigeonhole/quotient lemmas, verified both ways by Lean 4 and `antt-core --kernel both`).
8. **Related Work & Conclusion (1.5 pp):** MetaCoq / Coq-in-Coq, Dedukti / Lambdapi (logical frameworks for proof interoperability), Cubical Agda & cooltt, Sterling's synthetic Tait computability, Kapulkin–Lumsdaine simplicial model, Aczel iterative sets in type theory, Anthropic's empirical Mathlib/GRH port.
