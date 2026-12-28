# Prototype Bidirectional Translator & Benchmark Results (`tool/`)

This directory implements our stratified bidirectional proof-translation prototype between Lean 4 (`CIC`) and AnTT (`CCTT`), empirically validating the three-stratum architecture ($\mathcal{L} / \mathcal{S} / \mathcal{H}$):

- [`lean2antt_strat.py`](lean2antt_strat.py) — **Stratified Forward Translator** (`Lean 4 -> AnTT .core.antt`): inspects each Lean 4 declaration's exact kernel axiom footprint (`Lean.collectAxioms`) and kernel `Expr` AST structure (zero declaration-name dispatch), classifies declarations into Stratum $\mathcal{L}_{\mathrm{pure}}$, $\mathcal{L}_{\mathrm{cl}}$, $\mathcal{S}_{\mathrm{quot}}$, or $\mathcal{S}_{\mathrm{choice}}$, and emits self-contained AnTT core syntax targeting Stratum $\mathcal{L}$ directly (**zero `Coded` iterative-set codes, zero global `eps`** across all 5 benchmarks).
- [`test_statement_preservation.py`](test_statement_preservation.py) — **Adversarial Statement-Preservation Test Suite**: verifies name-independence via Test A (rename invariance on `Bench5_PigeonholeChoice`), Test B (adversarial name collision `ChoiceMismatch.total_choice_prop : Nonempty Bool`, verified by `antt check --no-cache` and `antt-core --kernel both` with 0 axioms and zero `S.ac`), and Test C (adversarial escaping `Classical.choice` cleanly rejected with an explicit error).
- [`antt2lean.py`](antt2lean.py) — **Reverse hSet Translator** (`AnTT binary export -> Lean 4`): parses AnTT's self-delimiting binary kernel export format (`antt stored items 2`, tags `0..54`), cryptographically verifies every item's SHA-256 digest before decoding, enforces the **Stratum $\mathcal{H}$ rejection gate** (Theorem 6b — rejecting `PathCon` on non-hSet HITs and univalent `V`/`VIn`/`VProj`/`Box`/`Cap` terms), and emits standalone Lean 4 files checked by Lean 4's kernel with **0 `sorry`**.
- [`benchmarks/`](benchmarks/) — 5 self-contained, zero-Mathlib, public pure-logic / elementary-mathematics benchmarks.

---

## 1. Reproducible Environment & Command Lines

All binary paths and scratch directories are configured purely via environment variables or CLI flags (no hardcoded local paths):

```bash
# Required tool binaries (Lean 4 v4.26.0 + AnTT release binaries)
export LEAN_BIN="${LEAN_BIN:-lean}"
export ANTT_BIN="${ANTT_BIN:-antt}"
export ANTT_CORE_BIN="${ANTT_CORE_BIN:-antt-core}"
export ANTT_EXPORT_BIN="${ANTT_EXPORT_BIN:-antt-export}"
export BENCH_DIR="${BENCH_DIR:-/tmp/cic-bench}"
mkdir -p "$BENCH_DIR/forward" "$BENCH_DIR/backward"
```

### Adversarial Statement-Preservation Tests (`tool/test_statement_preservation.py`)

```bash
python3 tool/test_statement_preservation.py
```

All three tests pass (both locally with Lean 4 and on `x86_64` Linux with `ANTT_BIN` and `ANTT_CORE_BIN` enabled):
- **Test A (Rename invariance):** Renaming `Bench5_PigeonholeChoice.total_choice_prop` $\to$ `total_choice_renamed` and `fin3_choice_prop` $\to$ `fin3_choice_renamed` produces byte-identical AnTT types and bodies (modulo identifier name) and passes `antt check --no-cache` + `antt-core --kernel both --allow-axioms S.ac`.
- **Test B (Adversarial name collision):** `ChoiceMismatch.total_choice_prop : Nonempty Bool := Nonempty.intro (Classical.choice (show Nonempty Bool from ⟨true⟩))` translates genuinely to `(("S.Trunc" {0}) "L.Bool")` = `(let this : (("S.Trunc" {0}) "L.Bool") = ("S.Trunc.in" "L.Bool.true") in this)` with **zero axioms** (`antt check --no-cache` and `antt-core --kernel both` pass without `--allow-axioms`, and output contains zero `S.ac`).
- **Test C (Adversarial escaping choice):** `ChoiceEscape.total_choice_prop : Bool := Classical.choice ⟨true⟩` cleanly fails with `RuntimeError: Unsupported Classical.choice occurrence...` rather than fabricating a different statement.

### Forward Translation + Dual-Kernel Verification + Binary Export

```bash
for b in Bench1_ClassicalLogic Bench2_PeanoInt Bench3_ListTree Bench4_Quotients Bench5_PigeonholeChoice; do
  python3 tool/lean2antt_strat.py "tool/benchmarks/${b}.lean" \
    -o "$BENCH_DIR/forward/${b}.core.antt" \
    --report "$BENCH_DIR/forward/${b}.report.json"
done

# Strict axiom-free benchmarks (ZERO --allow-axioms flag!)
for b in Bench2_PeanoInt Bench3_ListTree Bench4_Quotients; do
  "$ANTT_BIN" check --no-cache "$BENCH_DIR/forward/${b}.core.antt"
  "$ANTT_CORE_BIN" --kernel both "$BENCH_DIR/forward/${b}.core.antt"
  "$ANTT_EXPORT_BIN" "$BENCH_DIR/forward/${b}.core.antt" -o "$BENCH_DIR/forward/${b}.export"
done

# Classical / choice benchmarks (exact named axiom allowlisting!)
"$ANTT_BIN" check --no-cache --allow-axioms L.lem "$BENCH_DIR/forward/Bench1_ClassicalLogic.core.antt"
"$ANTT_CORE_BIN" --kernel both --allow-axioms L.lem "$BENCH_DIR/forward/Bench1_ClassicalLogic.core.antt"
"$ANTT_EXPORT_BIN" "$BENCH_DIR/forward/Bench1_ClassicalLogic.core.antt" -o "$BENCH_DIR/forward/Bench1_ClassicalLogic.export"

"$ANTT_BIN" check --no-cache --allow-axioms S.ac "$BENCH_DIR/forward/Bench5_PigeonholeChoice.core.antt"
"$ANTT_CORE_BIN" --kernel both --allow-axioms S.ac "$BENCH_DIR/forward/Bench5_PigeonholeChoice.core.antt"
"$ANTT_EXPORT_BIN" "$BENCH_DIR/forward/Bench5_PigeonholeChoice.core.antt" -o "$BENCH_DIR/forward/Bench5_PigeonholeChoice.export"
```

### Roundtrip Reverse Translation (`AnTT -> Lean 4`)

```bash
# Pure Stratum L (strict mode: zero HITs permitted)
python3 tool/antt2lean.py "$BENCH_DIR/forward/Bench2_PeanoInt.export" \
  -o "$BENCH_DIR/backward/Bench2_PeanoInt_RT.lean" --check-lean
python3 tool/antt2lean.py "$BENCH_DIR/forward/Bench3_ListTree.export" \
  -o "$BENCH_DIR/backward/Bench3_ListTree_RT.lean" --check-lean

# Classical / Quot / Choice hSet mode (--allow-hset-hits permits 0-truncated Trunc/Quot only)
python3 tool/antt2lean.py "$BENCH_DIR/forward/Bench1_ClassicalLogic.export" \
  -o "$BENCH_DIR/backward/Bench1_ClassicalLogic_RT.lean" --allow-hset-hits --check-lean
python3 tool/antt2lean.py "$BENCH_DIR/forward/Bench4_Quotients.export" \
  -o "$BENCH_DIR/backward/Bench4_Quotients_RT.lean" --allow-hset-hits --check-lean
python3 tool/antt2lean.py "$BENCH_DIR/forward/Bench5_PigeonholeChoice.export" \
  -o "$BENCH_DIR/backward/Bench5_PigeonholeChoice_RT.lean" --allow-hset-hits --check-lean
```

### Native AnTT Standard Library Reverse Translation & Stratum $\mathcal{H}$ Rejection

```bash
# Export AnTT's native `std` library (6,455 items, 12,850 SHA-256 digests)
"$ANTT_EXPORT_BIN" "$ANTT_STD_DIR" -o "$BENCH_DIR/backward/std.export"

# 1. Native hSet slices -> verified by Lean 4 kernel (0 axioms, 0 sorry)
python3 tool/antt2lean.py "$BENCH_DIR/backward/std.export" \
  --select std.List.Defs.length --select std.List.Defs.◌++◌ --select std.List.Defs.foldr \
  --select std.List.Defs.reverse_aux --select std.List.Defs.reverse --select std.List.Defs.map \
  --select std.List.Basic.append-nil --select std.List.Basic.append_assoc \
  -o "$BENCH_DIR/backward/std_List_RT.lean" --check-lean

# 2. Native Stratum H modules -> cleanly rejected (exit code 2, even with --allow-hset-hits!)
python3 tool/antt2lean.py "$BENCH_DIR/backward/std.export" --select std.Circle \
  -o /tmp/rej_circle.lean --allow-hset-hits
python3 tool/antt2lean.py "$BENCH_DIR/backward/std.export" --select std.Univalence \
  -o /tmp/rej_ua.lean --allow-hset-hits
```

---

## 2. Measured Forward Results (`Lean 4 -> AnTT`, `x86_64` Linux)

Verified with Lean 4 `v4.26.0`, `antt check --no-cache`, and **`antt-core --kernel both`** (running both the `new` and `proved` kernels with zero native extensions enabled):

| Benchmark | Lean Decls | Classified Strata | Lean Axioms | AnTT Items (def/data/rec) | AnTT Axioms Allowed | `Coded` / `eps` | Lean Export | Translate | `antt check` | `antt-core both` | Export Size |
|---|---:|---|---|---|---|:---:|---:|---:|---:|---:|---:|
| `Bench1_ClassicalLogic` | 6 | $\mathcal{L}_{\mathrm{pure}}, \mathcal{L}_{\mathrm{cl}}$ | `choice, propext, Quot` (via `em`) | 57 (50 / 4 / 3) | `L.lem` only | **0 / 0** | 1.89 s | 0.5 ms | 10.4 ms (`ok`) | 38.1 ms (`passed`) | 32.9 KB |
| `Bench2_PeanoInt` | 15 | $\mathcal{L}_{\mathrm{pure}}$ | none | 42 (37 / 3 / 2) | **none** (`clean`) | **0 / 0** | 0.75 s | 0.8 ms | 10.5 ms (`ok`) | 30.8 ms (`passed`) | 34.9 KB |
| `Bench3_ListTree` | 20 | $\mathcal{L}_{\mathrm{pure}}$ | none | 57 (52 / 3 / 2) | **none** (`clean`) | **0 / 0** | 0.76 s | 1.7 ms | 13.3 ms (`ok`) | 31.2 ms (`passed`) | 51.4 KB |
| `Bench4_Quotients` | 35 | $\mathcal{L}_{\mathrm{pure}}, \mathcal{S}_{\mathrm{quot}}$ | `Quot.sound` | 91 (84 / 5 / 2) | **none** (`clean`, 0-HIT) | **0 / 0** | 0.75 s | 1.7 ms | 14.4 ms (`ok`) | 41.8 ms (`passed`) | 70.4 KB |
| `Bench5_PigeonholeChoice` | 4 | $\mathcal{L}_{\mathrm{pure}}, \mathcal{S}_{\mathrm{choice}}$ | `Classical.choice` | 19 (15 / 4 / 0) | `S.ac` only | **0 / 0** | 0.72 s | 0.5 ms | 8.7 ms (`ok`) | 22.1 ms (`passed`) | 19.6 KB |

**Key empirical observations:**
1. **Stratification eliminates `Coded` and `eps` completely** across all 5 benchmarks (including quotients and classical choice!).
2. **Diaconescu de-escalation (`Bench1_ClassicalLogic`):** In Lean 4, `Classical.em` transitively pulls in `[Classical.choice, propext, Quot.sound]` via Diaconescu's theorem. Our stratified classifier detects that `Bench1` only invokes `Classical.em` (no direct `Quot` or `Classical.choice`) and emits pure Stratum $\mathcal{L}_{\mathrm{cl}}$ over `Ω`/`El` + `L.lem` alone—zero set theory, zero `ac`, zero `Quot`.
3. **Constructive quotient HIT (`Bench4_Quotients`):** Lean's `Quot` ($\mathbb{Z} \cong (\mathbb{N} \times \mathbb{N})/\sim$ and $\mathbb{Z}/2\mathbb{Z}$) compiles to AnTT's 0-truncated hub-and-spoke HIT `S.Quot` with **zero axioms** (`clean = true`).
4. **Formal $\varepsilon$-elimination in action (`Bench5_PigeonholeChoice`):** Constructive `pigeonhole_fin3_bool` and `fin3_choice_prop` require **zero axioms**, while `total_choice_prop` compiles directly via set-level `S.ac` + `S.Trunc` without introducing global `eps`.

---

## 3. Measured Reverse & Roundtrip Results (`AnTT -> Lean 4`)

Every run verifies 100% of item SHA-256 digests in the binary export prior to decoding, enforces the Theorem 6b Stratum $\mathcal{H}$ gate, and checks the emitted Lean 4 file with `lean` (`v4.26.0`, **0 `sorry`**, **0 `admit`**, **0 extra `axiom`**):

### 3a. Accepted Roundtrips & Native AnTT `std` Slices (`verified_lean4`)

| Target | Mode | SHA-256 Digests | Closure | Emitted Decls | Decode | Emit | Lean 4 Check | Lean `#print axioms` (Emitted Defs) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **Roundtrip `Bench1_ClassicalLogic`** | `--allow-hset-hits` | 121 | 57 | 44 | 2.3 ms | 1.8 ms | 0.33 s (`ok`) | 8/11 zero-ax (`peirce` 0 ax!); 3/11 `[choice, propext, Quot]` |
| **Roundtrip `Bench2_PeanoInt`** | strict $\mathcal{L}$ | 93 | 42 | 42 | 1.8 ms | 2.8 ms | 0.31 s (`ok`) | **28/28 zero axioms** (`[]`) |
| **Roundtrip `Bench3_ListTree`** | strict $\mathcal{L}$ | 123 | 57 | 57 | 2.2 ms | 4.2 ms | 0.39 s (`ok`) | **44/44 zero axioms** (`[]`) |
| **Roundtrip `Bench4_Quotients`** | `--allow-hset-hits` | 189 | 91 | 73 | 3.4 ms | 5.5 ms | 0.41 s (`ok`) | 43/59 zero-ax; 16/59 `[Classical.choice, Quot.sound]` |
| **Roundtrip `Bench5_PigeonholeChoice`** | `--allow-hset-hits` | 48 | 19 | 15 | 1.1 ms | 2.4 ms | 0.29 s (`ok`) | 2/5 zero-ax; 3/5 `[Classical.choice]` |
| **Native AnTT `std.Bool` slice** | strict $\mathcal{L}$ | 12,850 | 30 | 16 | 489.8 ms | 3.3 ms | 0.22 s (`ok`) | **15/15 zero axioms** (`[]`) |
| **Native AnTT `std.Nat` slice** | strict $\mathcal{L}$ | 12,850 | 57 | 29 | 481.9 ms | 3.3 ms | 0.23 s (`ok`) | **28/28 zero axioms** (`[]`) |
| **Native AnTT `std.List` slice** | strict $\mathcal{L}$ | 12,850 | 23 | 16 | 633.4 ms | 2.8 ms | 0.27 s (`ok`) | **13/13 zero axioms** (`[]`) |

- **Native AnTT `std.List` slice** translates universe-polymorphic `List.{u}`, `length`, `++`, `foldr.{u,k}`, `reverse_aux`, `reverse`, `map.{u,k}`, plus `std.List.Basic.append-nil` and `std.List.Basic.append_assoc` directly from AnTT's compiled `std.export` (5.75 MB, 6,455 items) into standalone Lean 4 verified with **0 axioms**.
- **Judgmental proof irrelevance preserved on roundtrip:** Mapping `L.El p` directly to Lean 4's `Prop` (`p = ofalse → False`) reproduces AnTT's `η_⊥`-induced proof irrelevance judgmentally in Lean 4's kernel.

### 3b. Theorem 6b Stratum $\mathcal{H}$ Rejection Gate (Exit Code 2)

| Target | Mode | SHA-256 Digests | Closure | Offending Items | Diagnostic Summary |
|---|---|---:|---:|---:|---|
| **Native AnTT `std.Circle`** | `--allow-hset-hits` | 12,850 | 280 | **29** | `std.Circle.S¹` (`loop`, `dims=1, tag=17`), `PathCon`, `std.Univalence.ua` (`V`, `tag=44`) |
| **Native AnTT `std.Univalence`** | `--allow-hset-hits` | 12,850 | 160 | **7** | `V(tag=44)`, `VIn(tag=45)`, `VProj(tag=46)` |
| **Native AnTT full `std.Bool`** | strict $\mathcal{L}$ | 12,850 | — | **2** | Automatically catches `Prim.∥◌∥₁` (`squash₁`) and `std.Univalence.ua` (`V`) inside `std.Bool`'s univalence lemma |
| **`Bench4_Quotients`** | strict $\mathcal{L}$ (no flag) | 189 | 91 | **6** | Catches internal `S.S1.loop`, `S.Quot.eq`, `S.Quot.spoke` (`dims=1, tag=17`) until `--allow-hset-hits` is enabled |

---

## 4. Honest Prototype Scope & Limitations

This prototype is a clean, transparent proof-of-concept validating our theorems empirically—not a drop-in replacement for a full Mathlib-scale translator:

1. **Forward translator (`lean2antt_strat.py`):**
   - Covers the stratified core of Lean 4 (`Sort`, `Pi`, `Lam`, `App`, `Let`, inductive types & `rec`/`casesOn`, `Eq`/`Eq.refl`/`Eq.rec`/`congrArg`/`propext`, `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind`/`Quot.sound`, `Classical.em`, `Classical.choice`, `Nonempty`, `And`/`Or`/`Exists`/`Not`/`False`/`True`).
   - Does **not** emit `Coded`/Aczel $V_\ell$ wrappers (by design—demonstrating that Stratum $\mathcal{L}$ and first-order Stratum $\mathcal{S}$ benchmarks require zero `Coded` codes). Arbitrary impredicative universe-polymorphic `Type u` quantification over non-algebraic types or `Acc.rec` well-founded recursion would require the full Stratum $\mathcal{S}$ `Coded` layer (Theorem 2).
   - Emits self-contained `.core.antt` files (with a minimal inline `L.*`/`S.*` prelude) rather than importing AnTT's surface `std` library.
2. **Reverse translator (`antt2lean.py`):**
   - Decodes the complete AnTT binary export format (`tags 0..54`) with full SHA-256 verification and detects every Stratum $\mathcal{H}$ construct (`PathCon`, `V`, `VIn`, `VProj`, `Box`, `Cap`).
   - On accepted $(\mathcal{L} + \mathcal{S}_{\mathrm{hSet}})$ items, supports non-dependent `Path` (`Ext`), `ExtLam` (reflexivity, `funext`, `HCom` symmetry/transitivity, `ap`/multi-path `Eq.rec`), 1D `Coe`/`FCoe` along paths, algebraic `data` types (including multi-recursive constructors with interleaved-to-grouped IH reordering), records (0-, 1-, 2-, and named $n$-field), `Ω`/`El` $\mapsto$ `Prop`, `∥·∥₁` $\mapsto$ `Nonempty`, and 0-truncated `S.Quot` $\mapsto$ `Quot`.
   - Does **not** yet translate dependent `PathP` (`Ext` where the fiber varies over `i : 𝕀`), explicit higher-dimensional `i : 𝕀` helper functions (`IType`, tag 20, such as AnTT's `List.ap_[]`), general indexed inductive families beyond `Prim.Id`, or arbitrary user-defined 0-truncated HITs outside the recognized `Trunc`/`Quot` schema.
   - Note on `Bench4_Quotients` roundtrip axioms: `CQuot.ind` returns into `Type 0` (matching AnTT's `Type`-valued `CPath` proofs) via `Classical.choice` + `Quot.ind`, so roundtripped quotient theorems depend on `[Classical.choice, Quot.sound]` in Lean 4 even though the source Lean file used `Prop`-valued `Eq` (`[Quot.sound]` only).
