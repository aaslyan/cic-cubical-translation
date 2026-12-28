# Separating Logic, Set Theory, and Homotopy Between Lean 4 (CIC) and Cartesian Cubical Type Theory (AnTT)

Standalone mathematical logic and type-theory research project. Completely self-contained and public-safe: all examples, theorems, and mechanization benchmarks use pure logic, type theory, and elementary mathematics.

## Core Thesis

Lean 4 (Calculus of Inductive Constructions with impredicative proof-irrelevant `Prop`, `propext`, `Quot`, and `Classical.choice`) and AnTT (predicative Cartesian Cubical Type Theory with `η` at the empty type, univalent `V`-types, higher inductive types, and opt-in `lem` and `ac`) are **not equivalent** as full foundational systems.

Lean 4 conflates *logic* and *set theory* (every type carries UIP via `Prop`-valued `Eq`) and lacks native higher homotopy types. Cartesian Cubical Type Theory keeps **three strata** separate:

1. **Stratum $\mathcal{L}$ — Pure Dependent Logic:** $\Pi$, $\Sigma$, algebraic types, decidable/strict propositions (`Prop` $\leftrightarrow$ `Ω`/`El` via $\eta_\bot$), hSet-restricted equality (`IsHSetL`). On our formalized Boolean-`Prop` core calculi (`CicL` / `CcttL`), the two systems are **bidirectionally equivalent and conservative** (zero axioms, zero `Coded`, zero `eps`).
2. **Stratum $\mathcal{S}$ — Classical Set Theory:** arbitrary sets (`IsSet` / Aczel iterative sets $V$), quotients (`Quot` $\leftrightarrow$ 0-truncated HITs), and choice (`Classical.choice` / `eps` vs. set-level `ac`). Here forward translation (`CicS -> CcttS`) is **sound** (with `IsProp`-guarded `squashOut` and outer path-transport casts), **provably non-conservative on type equality** (two empty types collapse in coded universes, with independence in `CicS` mechanized at level $\le 1$), paired with **reverse hSet soundness & coded-vs.-tagged model invariance** on universe-free statements (`NoUnivOrEmpty2`), and `eps` is **eliminable** over `‖Eps‖₁` under an explicit syntactic condition (sharp at level $\le 1$ via choice-dependent `Bad`).
3. **Stratum $\mathcal{H}$ — Higher Homotopy Types:** non-hSet HITs ($S^1$) and univalent universes. Strictly non-embeddable into `CicS` via any `Path ↦ Eq`-preserving translation (mechanized unconditionally at level $\le 1$), while the hSet-guarded fragment `CcttHSet` translates soundly **back** into `CicS + em`.

## Open Problems Addressed

Anthropic's public release of AnTT (`anthropics/rattle`, `antt/docs/overview.md` and `antt/mathlib/TRUST.md`) translated 230,940 Mathlib theorems from Lean 4 to AnTT empirically, while explicitly documenting four unresolved metatheoretic gaps:

1. No formal soundness or conservativity proof for the Lean 4 $\to$ AnTT (`Ω` + `Coded` iterative-set) translation.
2. No checked proof that universe-polymorphic Hilbert choice (`eps`) is conservative over set-level `ac + lem`.
3. No published consistency model for AnTT's Cartesian cubical rules together with `η` at `⊥`, `lem`, and `ac`.
4. No reverse translation (`AnTT -> Lean 4`) identifying the exact fragment where bidirectional proof transport holds.

This project investigates all four systematically over formalized core calculi (abstracting path/transport without explicit interval variables; full $\square$ and $\mathbb{I}$ appear in `ModelCore.lean` and the pen-and-paper semantics), combining a pen-and-paper equivariant Cartesian Kan cubical-set model (after Awodey 2023 / ACCRS 2024) with a 16,864-LOC zero-`sorry` Lean 4 mechanization of the core calculi, translations, counterexamples, and $\varepsilon$-elimination, plus a name-independent prototype bidirectional translation tool on pure-logic/math benchmarks.

## Project Structure

- [BLUEPRINT.md](BLUEPRINT.md) — full paper architecture: target venues, section outline, formal core calculi $\mathsf{CIC}_0$ and $\mathsf{CCTT}_0$, all six headline theorems, counterexamples, and related work.
- [PLAN.md](PLAN.md) — thorough phased execution plan (Phases 0–6), Lean 4 mechanization layout (`formal/`), bidirectional tool prototype (`tool/`), LaTeX paper build (`paper/`), verification gates, and risk mitigations.
- `formal/` *(Phase 1+)* — standalone Lean 4 mechanization (zero Mathlib dependency, standard axioms only).
- `tool/` *(Phase 4+)* — prototype bidirectional translator on the $\mathcal{L} + \mathcal{S}_{\mathrm{hSet}}$ fragment, tested on public logic/math benchmarks.
- `paper/` *(Phase 5+)* — LaTeX manuscript, diagrams, and reproducible artifact scripts.

## Status

| Phase | Scope | Status |
|---|---|---|
| Phase 0 | Literature audit, formal specification of $\mathsf{CIC}_0$ and $\mathsf{CCTT}_0$, blueprint & plan | Complete |
| Phase 1 | Lean 4 mechanization of Stratum $\mathcal{L}$ (syntax, typing, bidirectional translation, soundness & conservativity) | Complete |
| Phase 2 | Lean 4 mechanization of Stratum $\mathcal{S}$ (`Ω`, `Coded`, forward soundness, non-conservativity counterexample, `eps`-elimination) | Complete |
| Phase 3 | Classical Kan cubical-set consistency model of $\mathsf{CCTT} + \eta_\bot + \mathsf{lem} + \mathsf{ac}$ (paper proof + formalized finite/core fragments) | Complete |
| Phase 4a | Lean 4 mechanization of Reverse $\mathcal{L} + \mathcal{S}_{\mathrm{hSet}} \to \mathsf{CIC}$ translation (Thm 6a), reverse soundness & model invariance (Thm 3b), & Stratum $\mathcal{H}$ obstruction (Thm 6b) | Complete |
| Phase 4b | Prototype bidirectional translator (`tool/`) on pure-logic/math benchmarks | Complete |
| Phase 5 | LaTeX paper draft, related-work positioning, and reproducible artifact packaging | Complete |
| Phase 6 | Adversarial audit, axiom/sorry checks, visual PDF review, submission readiness | Complete |
