#!/usr/bin/env python3
"""
Adversarial statement-preservation test suite for `tool/lean2antt_strat.py` (P0-1 gate).

Verifies that `lean2antt_strat.py` NEVER dispatches on theorem or benchmark names:
  - Test A (Rename invariance): Renaming `Bench5_PigeonholeChoice.total_choice_prop` ->
    `total_choice_renamed` and `fin3_choice_prop` -> `fin3_choice_renamed` produces
    identical translated AnTT types and bodies (modulo identifier name).
  - Test B (Adversarial name collision): Compiling
      `ChoiceMismatch.total_choice_prop : Nonempty Bool := Nonempty.intro (Classical.choice ⟨true⟩)`
    translates genuinely to a `S.Trunc` `L.Bool` theorem (zero `S.ac`, zero general AC
    signature) — and if `ANTT_BIN`/`ANTT_CORE_BIN` are set, verifies it with `antt check`
    and `antt-core --kernel both`!
  - Test C (Adversarial escaping choice): A theorem returning an untruncated `Bool` via
    `Classical.choice` explicitly fails with an unsupported-construct error rather than
    silently emitting a different statement.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

TOOL_DIR = Path(__file__).resolve().parent
TRANSLATOR = TOOL_DIR / "lean2antt_strat.py"
BENCH5 = TOOL_DIR / "benchmarks" / "Bench5_PigeonholeChoice.lean"


def run_translator(lean_file: Path, out_file: Path, report_file: Path) -> subprocess.CompletedProcess:
    cmd = [
        sys.executable,
        str(TRANSLATOR),
        str(lean_file),
        "-o",
        str(out_file),
        "--report",
        str(report_file),
    ]
    lean_bin = os.environ.get("LEAN_BIN")
    if lean_bin:
        cmd.extend(["--lean", lean_bin])
    return subprocess.run(cmd, capture_output=True, text=True)


def extract_decl_sig_and_body(antt_src: str, ident: str) -> tuple[str, str]:
    sig_pat = re.compile(rf'^"{re.escape(ident)}"\s*:\s*(.+)$', re.M)
    val_pat = re.compile(rf'^"{re.escape(ident)}"\s*=\s*(.+)$', re.M)
    m_sig = sig_pat.search(antt_src)
    m_val = val_pat.search(antt_src)
    assert m_sig is not None, f"Missing type signature for {ident}"
    assert m_val is not None, f"Missing body definition for {ident}"
    return m_sig.group(1).strip(), m_val.group(1).strip()


def maybe_check_antt(antt_file: Path, allow_axioms: list[str]) -> None:
    antt_bin = os.environ.get("ANTT_BIN")
    antt_core_bin = os.environ.get("ANTT_CORE_BIN")
    ax_args = ["--allow-axioms", ",".join(allow_axioms)] if allow_axioms else []
    if antt_bin:
        r = subprocess.run([antt_bin, "check", "--no-cache"] + ax_args + [str(antt_file)],
                           capture_output=True, text=True)
        assert r.returncode == 0, f"antt check failed on {antt_file}:\n{r.stdout}\n{r.stderr}"
    if antt_core_bin:
        r = subprocess.run([antt_core_bin, "--kernel", "both"] + ax_args + [str(antt_file)],
                           capture_output=True, text=True)
        assert r.returncode == 0, f"antt-core both failed on {antt_file}:\n{r.stdout}\n{r.stderr}"


def test_a_rename_invariance(tmp: Path) -> None:
    print("[Test A] Rename invariance on Bench5_PigeonholeChoice...")
    orig_out = tmp / "bench5_orig.core.antt"
    orig_rep = tmp / "bench5_orig.report.json"
    r1 = run_translator(BENCH5, orig_out, orig_rep)
    assert r1.returncode == 0, f"Original Bench5 failed:\n{r1.stdout}\n{r1.stderr}"
    orig_src = orig_out.read_text(encoding="utf-8")

    renamed_lean = tmp / "Bench5_Renamed.lean"
    src_text = BENCH5.read_text(encoding="utf-8")
    src_text = src_text.replace("total_choice_prop", "total_choice_renamed")
    src_text = src_text.replace("fin3_choice_prop", "fin3_choice_renamed")
    renamed_lean.write_text(src_text, encoding="utf-8")

    ren_out = tmp / "bench5_ren.core.antt"
    ren_rep = tmp / "bench5_ren.report.json"
    r2 = run_translator(renamed_lean, ren_out, ren_rep)
    assert r2.returncode == 0, f"Renamed Bench5 failed:\n{r2.stdout}\n{r2.stderr}"
    ren_src = ren_out.read_text(encoding="utf-8")

    orig_tot_ty, orig_tot_val = extract_decl_sig_and_body(orig_src, "Bench5_PigeonholeChoice.total_choice_prop")
    ren_tot_ty, ren_tot_val = extract_decl_sig_and_body(ren_src, "Bench5_PigeonholeChoice.total_choice_renamed")
    assert orig_tot_ty == ren_tot_ty, f"Type mismatch on renamed total_choice:\n  {orig_tot_ty}\n  {ren_tot_ty}"
    assert orig_tot_val == ren_tot_val, f"Body mismatch on renamed total_choice:\n  {orig_tot_val}\n  {ren_tot_val}"

    orig_f3_ty, orig_f3_val = extract_decl_sig_and_body(orig_src, "Bench5_PigeonholeChoice.fin3_choice_prop")
    ren_f3_ty, ren_f3_val = extract_decl_sig_and_body(ren_src, "Bench5_PigeonholeChoice.fin3_choice_renamed")
    assert orig_f3_ty == ren_f3_ty, f"Type mismatch on renamed fin3_choice:\n  {orig_f3_ty}\n  {ren_f3_ty}"
    assert orig_f3_val == ren_f3_val, f"Body mismatch on renamed fin3_choice:\n  {orig_f3_val}\n  {ren_f3_val}"

    maybe_check_antt(ren_out, ["S.ac"])
    print("  PASS: Renamed declarations produce byte-identical AnTT types and bodies.")


def test_b_adversarial_name_collision(tmp: Path) -> None:
    print("[Test B] Adversarial name collision (ChoiceMismatch.total_choice_prop : Nonempty Bool)...")
    adv_lean = tmp / "ChoiceMismatch.lean"
    adv_lean.write_text(
        "namespace ChoiceMismatch\n"
        "theorem total_choice_prop : Nonempty Bool :=\n"
        "  Nonempty.intro (Classical.choice (show Nonempty Bool from ⟨true⟩))\n"
        "end ChoiceMismatch\n",
        encoding="utf-8",
    )
    adv_out = tmp / "ChoiceMismatch.core.antt"
    adv_rep = tmp / "ChoiceMismatch.report.json"
    r = run_translator(adv_lean, adv_out, adv_rep)
    assert r.returncode == 0, f"ChoiceMismatch failed unexpectedly:\n{r.stdout}\n{r.stderr}"
    src = adv_out.read_text(encoding="utf-8")

    # MUST NOT contain general AC axiom or general AC signature!
    assert '"S.ac"' not in src, f"FAIL: ChoiceMismatch output illegally contains S.ac!\n{src}"
    assert "(A : Type 0)" not in src, f"FAIL: ChoiceMismatch output illegally contains general AC signature!\n{src}"

    ty, val = extract_decl_sig_and_body(src, "ChoiceMismatch.total_choice_prop")
    assert '"S.Trunc"' in ty and '"L.Bool"' in ty, f"FAIL: Expected S.Trunc L.Bool type, got: {ty}"
    assert '"S.Trunc.in"' in val and '"L.Bool.true"' in val, f"FAIL: Expected S.Trunc.in L.Bool.true body, got: {val}"

    # Verify with AnTT dual kernels (ZERO axioms allowed!) if available
    maybe_check_antt(adv_out, [])
    print(f"  PASS: Translated genuinely to `{ty}` = `{val}` (0 axioms, no S.ac).")


def test_c_adversarial_escaping_choice(tmp: Path) -> None:
    print("[Test C] Adversarial escaping Classical.choice (must fail cleanly, never fabricate)...")
    esc_lean = tmp / "ChoiceEscape.lean"
    esc_lean.write_text(
        "namespace ChoiceEscape\n"
        "noncomputable def total_choice_prop : Bool :=\n"
        "  Classical.choice (show Nonempty Bool from ⟨true⟩)\n"
        "end ChoiceEscape\n",
        encoding="utf-8",
    )
    esc_out = tmp / "ChoiceEscape.core.antt"
    esc_rep = tmp / "ChoiceEscape.report.json"
    r = run_translator(esc_lean, esc_out, esc_rep)
    assert r.returncode != 0, "FAIL: Escaping Classical.choice should have raised an error!"
    assert "Unsupported Classical.choice" in (r.stderr + r.stdout), (
        f"Expected clear unsupported-choice error, got:\n{r.stdout}\n{r.stderr}"
    )
    print("  PASS: Escaping Classical.choice cleanly rejected with explicit error.")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="cic_stmt_pres_") as td:
        tmp = Path(td)
        test_a_rename_invariance(tmp)
        test_b_adversarial_name_collision(tmp)
        test_c_adversarial_escaping_choice(tmp)
    print("\nALL STATEMENT-PRESERVATION TESTS PASSED (Tests A, B, C).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
