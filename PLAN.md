# Thorough Execution Plan (Owner: Antigravity)

This plan governs the end-to-end execution of the `cic-cubical-translation` research project from clean skeleton to mechanized Lean 4 proofs, prototype bidirectional tool, and submission-ready LaTeX paper.

## Non-Negotiable Rules

1. **100% public-safe scope:** All examples, benchmarks, and artifacts are pure logic, type theory, and standard mathematics, with zero external or private repository references.
2. **Zero `sorry`, zero extra axioms in `formal/`:** Every Lean 4 theorem in `formal/` must check with only `propext`, `Classical.choice`, and `Quot.sound` (and ideally **zero axioms at all** for the constructive Stratum $\mathcal{L}$ syntactic theorems!).
3. **Honest layer attribution:** Always distinguish clearly between:
   - **Machine-checked in Lean 4** (core calculi $\mathsf{CIC}_0$ / $\mathsf{CCTT}_0$, translations, soundness, non-conservativity, $\varepsilon$-elimination, reverse hSet translation, separation of $\mathcal{H}$),
   - **Pen-and-paper mathematics** (the full Grothendieck-universe classical Kan cubical-set model of Theorem 5, with finite/structural core lemmas checked in Lean 4 where clean), and
   - **Empirical tool checks** (roundtrip translations checked by Lean 4 and `antt-core --kernel both`).
4. **Read-only external toolchains:** Never modify external compiler/verifier checkouts; invoke `antt` / `antt-core` / `antt-export` read-only via CLI flags/environment variables against temporary scratch directories.
5. **Sequential, bounded builds:** Keep `formal/` dependency-free (zero Mathlib) so `lake build` runs in seconds with low memory.

---

## Phase 0 — Setup & Grounding *(Done)*

- [x] Audit AnTT's exact rules (`docs/kernel/theory.md`), classical axioms (`coded/src/{Prop,Choice,Sets}.antt`), and documented trust gaps (`docs/overview.md`, `mathlib/TRUST.md`).
- [x] Establish the 3-stratum decomposition ($\mathcal{L}$, $\mathcal{S}$, $\mathcal{H}$) and exact statements of Theorems 1–6 in [BLUEPRINT.md](BLUEPRINT.md).
- [x] Initialize the standalone repository with `README.md`, `BLUEPRINT.md`, and `PLAN.md`.

---

## Phase 1 — Lean 4 Mechanization of Stratum $\mathcal{L}$ (Pure Dependent Logic)

**Goal:** Build a rock-solid, zero-Mathlib Lean 4 library `formal/` that formalizes the core calculi for Stratum $\mathcal{L}$ and proves **Theorem 1** (bidirectional soundness + logical conservativity).

### Deliverables (`formal/`)
1. `formal/lean-toolchain` + `formal/lakefile.toml`:
   - Pin to a clean Lean 4 release (matching local `elan` toolchain, zero external `require`s).
2. `formal/CicCubical/CicL.lean` — **Source Core $\mathsf{CIC}_{\mathcal{L}}$:**
   - Intrinsic or de Bruijn syntax for sorts (`Prop`, `Type u`), $\Pi$, $\Sigma$, `Empty`, `Unit`, `Bool`, `Nat`, `Eq` (in `Prop`), proof-irrelevant conversion ($\beta$, $\eta$, $\iota$, and `Prop` irrelevance), and typing judgment `HasType Γ t A`.
   - Admissibility of weakening, substitution, and conversion stability.
3. `formal/CicCubical/CcttL.lean` — **Target Core $\mathsf{CCTT}_{\mathcal{L}}$:**
   - Syntax for `Type ℓ`, `Ω` (`Bool`), `El p` (with `η_⊥` giving judgmental proof irrelevance for `El p`), $\Pi$ with $\eta$, records with $\eta$, `Empty`/`Unit`/`Bool`/`Nat`, `Path` (`≡`), `coe`/`refl`/`J` on hSets, and typing judgment `HasTypeC Δ e B`.
   - Formal proof inside `CcttL` that `El p` is judgmentally proof-irrelevant from record-$\eta$, function-$\eta$, and $\eta_\bot$.
4. `formal/CicCubical/TransL.lean` — **Bidirectional Translation on $\mathcal{L}$:**
   - `fwdL : CicL.Term → CcttL.Term` (maps `Prop ↦ Ω`, proofs `↦ El`, `Eq ↦ Path`, `Empty ↦ ⊥`, `Nat ↦ Nat`, etc.).
   - `bwdL : CcttL.Term → CicL.Term` (maps `Ω ↦ Prop`, `El ↦ proof`, `Path ↦ Eq`, `coe`/`hcom` on hSets `↦ Eq.rec`).
   - Substitution commuting lemmas (`fwdL_subst`, `bwdL_subst`).
   - **Theorem 1a (`fwdL_sound`)**: typing & conversion preservation $\mathsf{CIC}_{\mathcal{L}} \to \mathsf{CCTT}_{\mathcal{L}}$.
   - **Theorem 1b (`bwdL_sound`)**: typing & conversion preservation $\mathsf{CCTT}_{\mathcal{L}} \to \mathsf{CIC}_{\mathcal{L}}$.
   - **Theorem 1c (`conservativityL`)**: `bwdL (fwdL φ) ≈ φ` on closed $\mathcal{L}$-propositions, giving $\vdash_{\mathsf{CIC}_\mathcal{L}} \varphi \iff \vdash_{\mathsf{CCTT}_\mathcal{L}} \llbracket \varphi \rrbracket_\to$ (and symmetrically the other way).
5. `formal/CicCubical/AxiomCheck.lean` — `#print axioms` audit gate.

### Phase 1 Gate
- `lake build` passes with 0 warnings, 0 `sorry`, 0 `axiom`, and `#print axioms` shows empty (purely constructive!) or at most Lean's 3 standard axioms.

---

## Phase 2 — Lean 4 Mechanization of Stratum $\mathcal{S}$ (Set Theory, Non-Conservativity & $\varepsilon$-Elimination)

**Goal:** Extend `formal/` to Stratum $\mathcal{S}$ and machine-check **Theorems 2, 3a, 4a, and 4b**.

### Deliverables (`formal/CicCubical/`)
1. `formal/CicCubical/IterSet.lean` — **Abstract Iterative-Set / `Coded` Interface:**
   - Formalizes `V` (Aczel iterative sets), `Coded α` (embedding into `V`), `U := Σ α, Coded α`, `U`-extensionality (equal image in `V` implies equal codes/types in `U`), `Quot` (0-truncated quotient), and `Eps {ℓ}`.
2. `formal/CicCubical/TransS.lean` — **Forward Set-Theoretic Translation (Theorem 2):**
   - Extends `CicL` to `CicS` (`propext`, `Quot`, `Classical.choice`) and `CcttL` to `CcttS` (`lem`, `ac`, `Coded`, `U`, `eps`, path-cast combinators).
   - Proves `fwdS_sound`: every well-typed `CicS` derivation translates to a well-typed `CcttS` derivation, with explicit trace-casting lemmas for `Eq.rec` / `Quot.rec` / `Acc.rec`.
3. `formal/CicCubical/NonConservativity.lean` — **Exact Non-Conservativity Witness (Theorem 3a):**
   - Defines two distinct empty types `Empty1`, `Empty2` in `CicS`.
   - Proves **in `CcttS`**: `coded_empty_eq : U_eq (fwdS Empty1) (fwdS Empty2)` (both inject into $\emptyset \in V_0$).
   - Proves **model-theoretically in Lean 4** (constructing two explicit small models of `CicS`: one where `Empty1` and `Empty2` have distinct tags so `Empty1 ≠ Empty2`, and one extensional model where `Empty1 = Empty2`) that `CicS` neither proves nor refutes `Empty1 = Empty2`.
   - Concludes formal **non-conservativity** of `CicS → CcttS(Coded)` on type-equality statements!
4. `formal/CicCubical/EpsElim.lean` — **Formal $\varepsilon$-Elimination & Sharpness Counterexample (Theorem 4):**
   - Defines level-footprint tracking `epsLevels : Deriv → Finset Nat` and `epsFree : Expr → Prop`.
   - **Theorem 4a (`eps_elim`)**: any derivation of an `eps`-free hProp $\varphi$ in `CcttS + eps` (with finite level footprint and no parameterless inductive naming `eps`) transforms constructively into a derivation of $\varphi$ in `CcttS` using only `ac + lem` (via level-abstraction + `∥∥₁_elim` on `eps_exists`).
   - **Theorem 4b (`eps_elim_sharp`)**: formalizes a minimal signature containing a parameterless inductive `Bad` whose constructor references `eps`, and proves the obstruction to context-abstraction elimination.

### Phase 2 Gate
- `lake build` green, 0 `sorry`, `#print axioms` clean, all of Theorems 1, 2, 3a, 4a, 4b machine-checked.

---

## Phase 3 — Relative Consistency Model of $\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac}$ (Theorem 5)

**Goal:** Write a completely rigorous, referee-proof mathematical proof of **Theorem 5** (classical Kan cubical-set model in $\mathsf{ZFC}$ + Grothendieck universes), and mechanize the key structural/categorical core lemmas in Lean 4 so there are zero hidden gaps.

### Deliverables
1. `paper/proofs/consistency-model.md` (later integrated into `paper/sec5_consistency.tex`):
   - **Section 5.1 — Presheaf Obstruction to `lem`:** Crisp proof showing why constructive presheaf Cartesian cubical sets (with non-trivial $\mathbb{I}$ and standard presheaf subobject classifier $\Omega_{\mathrm{psh}}$) refute `lem` globally.
   - **Section 5.2 — The Classical Kan Cubical-Set Model ($\mathbf{cSet}_{\mathrm{Kan}}$ over $\mathsf{ZFC} + \{\mathcal{U}_n\}$):**
     - Base category: Cartesian cube category $\square$ (finite products of $\{0, 1\}$, projections, diagonals, face maps).
     - Cofibrations $\mathbb{F}$: classical decidable sieves / finite unions of face equations; check locality (`X1`) and exactness of pasting.
     - Types at level $\ell$: classical Kan fibrations (`coe` and `hcom` structure) with fibers in $\mathcal{U}_\ell$, verifying $\Pi$, $n$-ary records with strict $\eta$, extension/path types, $V$-types & formal composites (classical univalence after Angiuli–Favonia–Harper / Awodey–Cavallo–Coquand–Riehl–Sattler).
     - **Strict empty-type $\eta_\bot$:** prove the empty presheaf $\emptyset$ is strictly initial and Kan, so any two sections $u, v : \Gamma \to \emptyset$ (and hence any two sections of `El p := (p ≡ false) → ⊥`) are **identically equal in the model** (judgmental equality!).
     - **Validity of `lem`:** prove that any Kan fibration $P \to \Gamma$ whose fibers are hProps (contractible or empty) is locally constant along every cubical path (by `coe`), hence constant on each connected component of $\Gamma$; using classical $\mathsf{ZFC}$ choice of truth values per connected component gives a global Kan section of `Dec P`!
     - **Validity of `ac`:** for 0-truncated (discrete / hSet) Kan fibrations $A \to \Gamma$ and $B \to \Gamma.A$, every path in $A$ is degenerate up to homotopy and connected components correspond to discrete fibers, so ZFC's Axiom of Choice produces a well-defined Kan section witnessing `ac`.
     - **Non-degeneracy of $\mathcal{H}$:** verify the cubical circle $S^1$ has $\pi_1(S^1) \cong \mathbb{Z}$ in this exact same model — proving `η_⊥ + lem + ac` is consistent **together with** higher homotopy types and univalence!
   - **Section 5.3 — Soundness & Relative Consistency Corollary:** Combine the model with Theorem 4 (`eps`-elimination) to conclude $\mathsf{Con}(\mathsf{ZFC} + \text{universes}) \implies \mathsf{Con}(\mathsf{CCTT}_0 + \eta_\bot + \mathsf{lem} + \mathsf{ac} + \mathsf{eps})$.
2. `formal/CicCubical/ModelCore.lean` *(Lean 4 sanity check of the critical steps)*:
   - Mechanize in Lean 4 (using Lean's classical `Prop`/`Classical.choice` as the metalogic!) the two subtle lemmas that referees scrutinize most:
     1. **Empty-type strict initiality & `El` judgmental irrelevance** in a presheaf/fibred category,
     2. **Connected-component constancy of hProp fibrations** (`IsProp` fiber + path transport $\implies$ constant on path components $\implies$ classical `Dec` splitting!).

### Phase 3 Gate
- Complete, self-contained proof checked line-by-line against every rule of `antt/docs/kernel/theory.md` (especially `X1`, `η_⊥`, `V`-types, `lem`, `ac`), plus `ModelCore.lean` building cleanly with 0 `sorry`.

---

## Phase 4 — Reverse hSet Translation, Separation of $\mathcal{H}$, and Bidirectional Prototype (Theorem 6 + Artifact)

**Goal:** Mechanize **Theorem 6** (reverse translation of $\mathcal{L} + \mathcal{S}_{\mathrm{hSet}} \to \mathsf{CIC}$ and strict impossibility of native $\mathcal{H} \to \mathsf{CIC}$), and build a small, clean **prototype bidirectional translator** evaluated on pure-logic & elementary-math benchmarks.

### Deliverables
1. `formal/CicCubical/ReverseHSet.lean` — **Theorem 6a & 6b:**
   - Formalizes `CcttHSet` ($\mathcal{L} + \mathcal{S}_{\mathrm{hSet}}$: types carrying `IsSet` witnesses, `Ω`/`El`, 0-truncated quotients, `lem`, `ac`).
   - Defines `bwdHSet : CcttHSet → CicS` and proves soundness (`bwdHSet_sound`), plus combines with `fwdS_sound` for **Theorem 3b** (conservativity on type-equality-free statements).
   - **Theorem 6b (`homotopy_obstruction`)**: proves formally that no equality-preserving translation can map a type with a non-trivial loop (`∃ x : A, ∃ p : x ≡ x, p ≠ refl`) into Lean's `Eq` (since `Eq` proves `∀ p : x = x, p = rfl`).
2. `tool/` — **Prototype Bidirectional Proof-Transport Artifact (Pure Logic/Math Benchmarks):**
   - **Forward path:** Uses AnTT's `tools/translate/` (read-only) + a small generic `StdBridge` on pure-logic/math benchmarks.
   - **Reverse path (`tool/antt2lean.py`):** Reads `antt-core --show` / core term export for AnTT modules in the $\mathcal{L} + \mathcal{S}_{\mathrm{hSet}}$ fragment and emits checkable Lean 4 terms (`Prop`, `Eq`, `Quot`, `Classical.em`/`Classical.choice`), verified by Lean 4's kernel!
   - **Public benchmark suite (`tool/benchmarks/`):** 5 clean, pure-math/logic suites tested **roundtrip** (`Lean 4 -> AnTT -> antt-core --kernel both -> Lean 4`):
     1. Propositional & first-order classical logic (De Morgan, Peirce's law, Drinker's paradox — testing `Ω` / `lem` / `η_⊥`),
     2. Peano & integer arithmetic + structural induction (testing $\mathcal{L}$ without `Coded`/`eps`),
     3. List & binary-tree algebraic laws (testing Hedberg hSets and `Path ↔ Eq`),
     4. Quotient constructions ($\mathbb{Z}$ as $(\mathbb{N} \times \mathbb{N}) / \sim$, modular arithmetic $\mathbb{Z}/n\mathbb{Z}$ — testing Stratum $\mathcal{S}$ quotients),
     5. Finite-set pigeonhole & classical choice witness (testing `ac` / `eps`-elimination in practice).

### Phase 4 Gate
- All 6 theorems (`Thm 1–6`) mechanized in `formal/` with 0 `sorry` and clean `#print axioms`.
- All 5 public benchmarks pass roundtrip verification in both Lean 4 and `antt-core --kernel both` (on `server`), with timing and TCB table recorded.

---

## Phase 5 — LaTeX Paper Drafting & Visual Artifact Generation

**Goal:** Write a publication-grade LaTeX paper (`paper/main.tex`) with crisp inference rules, commutative diagrams (TikZ), tables, related-work analysis, and artifact appendix.

### Deliverables (`paper/`)
- `paper/main.tex` + `paper/refs.bib` + `paper/Makefile` (clean `pdflatex` + `bibtex` build).
- TikZ figures:
  - Figure 1: Three-stratum architecture ($\mathcal{L} / \mathcal{S} / \mathcal{H}$) and exact arrows (sound, conservative, non-conservative, impossible).
  - Figure 2: Commutative diagram of $\varepsilon$-elimination over `ac + lem` and the parameterless-inductive obstruction.
  - Figure 3: Classical Kan cubical-set model separation (`Ω` / strict $\emptyset$ / discrete hSet subuniverse / higher fibrant types).
- Complete BibTeX citing Sterling (2021), Angiuli et al. (ABCFHL, CH), Coquand–Huber–Mörtberg, Kapulkin–Lumsdaine (2021), Awodey, Aczel (1978), Hedberg (1998), MetaCoq (Sozeau et al.), Dedukti/Lambdapi (Assaf et al.), Lean 4 (de Moura & Ullrich), Carneiro (Lean 4 metatheory), and Anthropic's AnTT (2026).

---

## Phase 6 — Adversarial Audit & Submission Readiness

1. **Formalization audit:** Fresh `lake clean && lake build` on `formal/`; automated `sorry`/`axiom` scan; `#print axioms` table verified against every claim in the paper.
2. **Mathematical audit:** Line-by-line check of Theorem 5 (classical Kan cubical-set model) for any hidden constructive/cofibration subtlety (especially `lem` compatibility with non-trivial `𝕀` paths and strict `η_⊥` under substitution).
3. **Visual PDF inspection:** Compile `paper/main.pdf`, inspect every single page visually (zero overfull hboxes, clean TikZ alignment, crisp typography).
4. **Public-hygiene audit:** Grep entire repo to confirm zero references to any private project, host, or internal path.

---

## Key Technical Risks & Mitigations

| Risk | Why it could bite | Mitigation |
|---|---|---|
| **Substitutional complexity in `formal/`** | Raw de Bruijn arithmetic in full dependent type theory can blow up proof length | Keep `CicL`/`CcttL` core calculi minimal and clean (intrinsic or well-scoped de Bruijn with `Autosubst`-style minimal renaming/substitution lemmas); factor `Prop`/`Ω` and `Eq`/`Path` cleanly |
| **Subtlety in `lem` + `𝕀` in Theorem 5** | Naive `lem` on arbitrary presheaves fails because a presheaf can be inhabited at $0$ and empty at $1$ | Restrict `lem` (exactly as AnTT does!) to **Kan fibrant hProps**: `coe` transports witnesses across every interval line, so truth value is invariant on every connected component of the base! |
| **Strict `η_⊥` vs. Kan fibrancy** | Checking whether the empty presheaf $\emptyset$ satisfies Kan `coe`/`hcom` and strict $\eta$ simultaneously | Verify carefully: $\emptyset$ has no partial elements over non-empty cofibrations (except vacuously over $\bot$), and any two maps into $\emptyset$ agree strictly on every context where $\emptyset$ is inhabited (which is only the empty context slice $\emptyset$ itself)! Check interaction with `X1` locality explicitly in Phase 3 |
| **AnTT core export format in Phase 4** | AnTT's `antt-core` export syntax is new and evolving | Keep `tool/antt2lean.py` isolated to a clean, documented core AST parser against AnTT's `docs/export-format.md` |
