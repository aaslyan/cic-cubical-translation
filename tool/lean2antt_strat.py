#!/usr/bin/env python3
"""
tool/lean2antt_strat.py — Stratified Forward Translator (Lean 4 -> AnTT .core.antt)

Implements the three-stratum translation architecture:
  - Stratum L (pure):        algebraic inductives, Pi, Path/Eq, 0 axioms, 0 Coded, 0 eps
  - Stratum L_cl (classical): strict Omega/El (via eta_bot) + lem, 0 Coded, 0 ac, 0 eps
  - Stratum S (quotients):   0-truncated HIT SetQuot (cls/eq/hub/spoke), 0 axioms in AnTT
  - Stratum S (choice):      set-level ac with formal eps-elimination (Theorem 4a), 0 eps

Stage 1 invokes Lean 4 (`LEAN_BIN` or `--lean`) to kernel-check the input `.lean`
file, collect exact Lean kernel axioms (`Lean.collectAxioms`), classify every
user declaration into its stratum, and export the kernel `Expr` DAG as JSON.
Stage 2 compiles the kernel DAG into a self-contained AnTT `.core.antt` file
that can be checked directly by `antt check`, `antt-core --kernel both`, and
exported to binary format via `antt-export`.

All tool paths are configured via CLI flags or environment variables (`LEAN_BIN`).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


# ---------------------------------------------------------------------------
# Stage 1: Lean 4 Kernel Inspector & Expr JSON Exporter
# ---------------------------------------------------------------------------

LEAN_EXPORTER_SNIPPET = r"""
open Lean in
private partial def _cicLevelToJson : Level → Json
  | .zero => Json.arr #[Json.str "zero"]
  | .succ l => Json.arr #[Json.str "succ", _cicLevelToJson l]
  | .max l₁ l₂ => Json.arr #[Json.str "max", _cicLevelToJson l₁, _cicLevelToJson l₂]
  | .imax l₁ l₂ => Json.arr #[Json.str "imax", _cicLevelToJson l₁, _cicLevelToJson l₂]
  | .param n => Json.arr #[Json.str "param", Json.str n.toString]
  | .mvar _ => Json.arr #[Json.str "zero"]

open Lean in
private partial def _cicExprToJson : Expr → Json
  | .bvar i => Json.arr #[Json.str "bvar", Json.num i]
  | .sort l => Json.arr #[Json.str "sort", _cicLevelToJson l]
  | .const n ls =>
      Json.arr #[Json.str "const", Json.str n.toString, Json.arr (ls.toArray.map _cicLevelToJson)]
  | .app f a => Json.arr #[Json.str "app", _cicExprToJson f, _cicExprToJson a]
  | .lam n ty body _ =>
      Json.arr #[Json.str "lam", Json.str n.toString, _cicExprToJson ty, _cicExprToJson body]
  | .forallE n ty body _ =>
      Json.arr #[Json.str "forallE", Json.str n.toString, _cicExprToJson ty, _cicExprToJson body]
  | .letE n ty val body _ =>
      Json.arr #[Json.str "letE", Json.str n.toString, _cicExprToJson ty, _cicExprToJson val, _cicExprToJson body]
  | .proj s idx e =>
      Json.arr #[Json.str "proj", Json.str s.toString, Json.num idx, _cicExprToJson e]
  | .mdata _ e => _cicExprToJson e
  | .lit (.natVal n) => Json.arr #[Json.str "natLit", Json.num n]
  | .lit (.strVal s) => Json.arr #[Json.str "strLit", Json.str s]
  | _ => Json.arr #[Json.str "other"]

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let nsPrefix := "__NS_PREFIX__."
  let mut topUsers : Array Name := #[]
  for (n, _) in env.constants.map₂.toList do
    if n.toString.startsWith nsPrefix then
      let rest := n.toString.drop nsPrefix.length
      if !rest.contains '.' then
        topUsers := topUsers.push n
  let mut visited : NameSet := {}
  let mut order : Array Name := #[]
  let mut extConsts : NameSet := {}
  let mut stack : List (Name × Bool) := topUsers.toList.map (fun n => (n, false))
  while !stack.isEmpty do
    let (n, done) :: rest := stack | break
    stack := rest
    if done then
      order := order.push n
      continue
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    if !n.toString.startsWith nsPrefix then
      extConsts := extConsts.insert n
      continue
    stack := (n, true) :: stack
    let mut deps : Array Name := #[]
    for c in ci.type.getUsedConstants do deps := deps.push c
    match ci with
    | .defnInfo v =>
        for c in v.value.getUsedConstants do deps := deps.push c
    | .thmInfo v =>
        for c in v.value.getUsedConstants do deps := deps.push c
    | .inductInfo v =>
        for ct in v.ctors do
          match env.find? ct with
          | some cci => for c in cci.type.getUsedConstants do deps := deps.push c
          | none => pure ()
    | .ctorInfo v =>
        deps := deps.push v.induct
    | .recInfo v =>
        deps := deps.push v.getMajorInduct
    | _ => pure ()
    for d in deps do
      if d != n then
        if d.toString.startsWith nsPrefix then
          if !visited.contains d then
            stack := (d, false) :: stack
        else
          extConsts := extConsts.insert d
  let mut declJsons : Array Json := #[]
  for n in order do
    let some ci := env.find? n | continue
    let ax ← collectAxioms n
    let isTop := topUsers.contains n
    let lps := ci.levelParams.toArray.map (fun l => Json.str l.toString)
    let baseFields : List (String × Json) := [
      ("name", Json.str n.toString),
      ("isTop", Json.bool isTop),
      ("levelParams", Json.arr lps),
      ("type", _cicExprToJson ci.type),
      ("axioms", Json.arr (ax.map (fun a => Json.str a.toString)))
    ]
    let obj := match ci with
      | .inductInfo v =>
          let ctors := v.ctors.toArray.map fun ct =>
            match env.find? ct with
            | some (.ctorInfo c) =>
                Json.mkObj [
                  ("name", Json.str c.name.toString),
                  ("type", _cicExprToJson c.type),
                  ("numParams", Json.num c.numParams),
                  ("numFields", Json.num c.numFields)
                ]
            | _ => Json.null
          Json.mkObj (baseFields ++ [
            ("kind", Json.str "induct"),
            ("numParams", Json.num v.numParams),
            ("numIndices", Json.num v.numIndices),
            ("ctors", Json.arr ctors)
          ])
      | .defnInfo v =>
          Json.mkObj (baseFields ++ [
            ("kind", Json.str "defn"),
            ("value", _cicExprToJson v.value)
          ])
      | .thmInfo v =>
          Json.mkObj (baseFields ++ [
            ("kind", Json.str "thm"),
            ("value", _cicExprToJson v.value)
          ])
      | .ctorInfo v =>
          Json.mkObj (baseFields ++ [
            ("kind", Json.str "ctor"),
            ("induct", Json.str v.induct.toString),
            ("numParams", Json.num v.numParams),
            ("numFields", Json.num v.numFields)
          ])
      | .recInfo v =>
          Json.mkObj (baseFields ++ [
            ("kind", Json.str "rec"),
            ("induct", Json.str v.getMajorInduct.toString),
            ("numParams", Json.num v.numParams),
            ("numMotives", Json.num v.numMotives),
            ("numMinors", Json.num v.numMinors),
            ("numIndices", Json.num v.numIndices)
          ])
      | _ =>
          Json.mkObj (baseFields ++ [("kind", Json.str "other")])
    declJsons := declJsons.push obj
  let out := Json.mkObj [
    ("namespace", Json.str "__NS_PREFIX__"),
    ("decls", Json.arr declJsons),
    ("extConsts", Json.arr (extConsts.toList.toArray.map (fun c => Json.str c.toString)))
  ]
  IO.println ("__CIC_IR_JSON_START__\n" ++ out.compress ++ "\n__CIC_IR_JSON_END__")
"""


def detect_namespace(src: str, fallback: str) -> str:
    m = re.search(r"^\s*namespace\s+([A-Za-z0-9_']+)", src, re.MULTILINE)
    return m.group(1) if m else fallback


def extract_lean_ir(lean_file: Path, lean_bin: str) -> Tuple[Dict[str, Any], float]:
    src = lean_file.read_text(encoding="utf-8")
    ns = detect_namespace(src, lean_file.stem)
    snippet = LEAN_EXPORTER_SNIPPET.replace("__NS_PREFIX__", ns)
    combined = "import Lean\n" + src + "\n" + snippet

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(combined)
        tmp_path = Path(tf.name)

    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [lean_bin, str(tmp_path)],
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        if tmp_path.exists():
            tmp_path.unlink()
    dt = time.perf_counter() - t0

    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean 4 kernel check failed for {lean_file} (exit {proc.returncode}):\n"
            f"{proc.stdout}\n{proc.stderr}"
        )

    m = re.search(
        r"__CIC_IR_JSON_START__\n(.*?)\n__CIC_IR_JSON_END__",
        proc.stdout,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Failed to locate IR JSON in Lean output for {lean_file}")
    return json.loads(m.group(1)), dt


# ---------------------------------------------------------------------------
# Stage 2: Stratum Classification & Dependency Audit
# ---------------------------------------------------------------------------

def collect_expr_consts(expr: Any, out: Set[str]) -> None:
    if not isinstance(expr, list) or not expr:
        return
    tag = expr[0]
    if tag == "const":
        out.add(expr[1])
    elif tag == "app":
        collect_expr_consts(expr[1], out)
        collect_expr_consts(expr[2], out)
    elif tag in ("lam", "forallE"):
        collect_expr_consts(expr[2], out)
        collect_expr_consts(expr[3], out)
    elif tag == "letE":
        collect_expr_consts(expr[2], out)
        collect_expr_consts(expr[3], out)
        collect_expr_consts(expr[4], out)
    elif tag == "proj":
        collect_expr_consts(expr[3], out)


def classify_module(ir: Dict[str, Any]) -> Dict[str, Any]:
    """Classify every top-level declaration and the whole module into L / L_cl / S."""
    decls_by_name = {d["name"]: d for d in ir["decls"]}

    # Transitive direct external constants for each user declaration
    def direct_exts(name: str, seen: Set[str]) -> Set[str]:
        if name in seen:
            return set()
        seen.add(name)
        d = decls_by_name.get(name)
        if not d:
            return {name}
        used: Set[str] = set()
        collect_expr_consts(d["type"], used)
        if "value" in d:
            collect_expr_consts(d["value"], used)
        if "ctors" in d:
            for ct in d["ctors"]:
                collect_expr_consts(ct["type"], used)
        res: Set[str] = set()
        for c in used:
            if c in decls_by_name:
                res |= direct_exts(c, seen)
            else:
                res.add(c)
        return res

    per_decl = []
    module_strata: Set[str] = set()
    for d in ir["decls"]:
        if not d["isTop"]:
            continue
        ax = set(d["axioms"])
        exts = direct_exts(d["name"], set())
        uses_quot = any(c.startswith("Quot") for c in exts)
        uses_choice_direct = "Classical.choice" in exts
        uses_em = "Classical.em" in exts
        uses_propext_direct = "propext" in exts

        if uses_quot and uses_choice_direct:
            stratum = "S-quot+choice"
        elif uses_quot:
            stratum = "S-quot"
        elif uses_choice_direct:
            stratum = "S-choice"
        elif uses_em or uses_propext_direct:
            stratum = "L-classical"
        elif not ax:
            stratum = "L-pure"
        else:
            stratum = "S-other"

        eps_eliminable = False
        if stratum == "S-choice":
            # Check Theorem 4a: eps-free hProp conclusion (Nonempty ...), finite levels
            t_consts: Set[str] = set()
            collect_expr_consts(d["type"], t_consts)
            # Walk to return head of forallE chain
            ret = d["type"]
            while isinstance(ret, list) and ret[0] == "forallE":
                ret = ret[3]
            head = ret
            while isinstance(head, list) and head[0] == "app":
                head = head[1]
            if (
                "Classical.choice" not in t_consts
                and isinstance(head, list)
                and head[0] == "const"
                and head[1] == "Nonempty"
            ):
                eps_eliminable = True

        module_strata.add(stratum)
        per_decl.append({
            "name": d["name"],
            "kind": d["kind"],
            "stratum": stratum,
            "lean_axioms": sorted(ax),
            "direct_ext_flags": sorted(
                c for c in exts
                if c.startswith("Quot") or c.startswith("Classical") or c == "propext"
            ),
            "eps_eliminable": eps_eliminable,
        })

    return {
        "namespace": ir["namespace"],
        "strata_present": sorted(module_strata),
        "declarations": per_decl,
        "ext_consts": sorted(ir["extConsts"]),
    }


# ---------------------------------------------------------------------------
# Stage 3: Stratified Compilation of Lean 4 Kernel Expr -> AnTT .core.antt
# ---------------------------------------------------------------------------

def sanitize_ident(name: str) -> str:
    """Make a valid AnTT core identifier (quoted if it contains dots/specials)."""
    return f'"{name}"'


def antt_var_name(raw: str, depth: int, used: Set[str]) -> str:
    base = re.sub(r"[^A-Za-z0-9_]", "_", raw or "x")
    if not base or not (base[0].isalpha() or base[0] == "_"):
        base = "x_" + base
    if base in {"data", "record", "elim", "let", "in", "where", "Type", "Path", "PathP",
                "Ext", "Sub", "coe", "hcom", "com", "axiom", "symbol", "sealed", "V", "Vin",
                "Vproj", "box", "cap", "fcoe", "tcoe", "𝕀", "𝔽"}:
        base = base + "_"
    cand = base
    if cand in used:
        cand = f"{base}_{depth}"
    k = 0
    while cand in used:
        k += 1
        cand = f"{base}_{depth}_{k}"
    return cand


def lean_level_to_antt(lvl: Any) -> str:
    """Uniformly map a Lean universe Level to an AnTT universe level:
      zero        -> 0   (Prop -> Type 0)
      succ zero   -> 0   (Type 0 -> Type 0)
      succ l (l≠0)-> lean_level_to_antt(l) + 1
      param u     -> u
      max / imax  -> ⊔
    """
    tag = lvl[0]
    if tag == "zero":
        return "0"
    if tag == "param":
        return lvl[1]
    if tag == "succ":
        inner = lvl[1]
        if inner[0] == "zero":
            return "0"
        sub = lean_level_to_antt(inner)
        if sub.isdigit():
            return str(int(sub) + 1)
        return f"({sub} + 1)"
    if tag in ("max", "imax"):
        a = lean_level_to_antt(lvl[1])
        b = lean_level_to_antt(lvl[2])
        if a == b:
            return a
        if a == "0":
            return b
        if b == "0":
            return a
        if a.isdigit() and b.isdigit():
            return str(max(int(a), int(b)))
        return f"({a} ⊔ {b})"
    return "0"


def level_to_antt(lvl: Any, is_sort: bool = False) -> str:
    return lean_level_to_antt(lvl)


def sort_param_level(lvl: Any) -> str:
    return lean_level_to_antt(lvl)


def peel_apps(expr: Any) -> Tuple[Any, List[Any]]:
    args: List[Any] = []
    cur = expr
    while isinstance(cur, list) and cur[0] == "app":
        args.append(cur[2])
        cur = cur[1]
    args.reverse()
    return cur, args


def shift_bvars(expr: Any, delta: int, cutoff: int = 0) -> Any:
    if not isinstance(expr, list) or not expr:
        return expr
    t = expr[0]
    if t == "bvar":
        return ["bvar", expr[1] + delta if expr[1] >= cutoff else expr[1]]
    if t == "app":
        return ["app", shift_bvars(expr[1], delta, cutoff), shift_bvars(expr[2], delta, cutoff)]
    if t in ("lam", "forallE"):
        return [t, expr[1], shift_bvars(expr[2], delta, cutoff), shift_bvars(expr[3], delta, cutoff + 1)]
    if t == "letE":
        return ["letE", expr[1], shift_bvars(expr[2], delta, cutoff),
                shift_bvars(expr[3], delta, cutoff), shift_bvars(expr[4], delta, cutoff + 1)]
    if t == "proj":
        return ["proj", expr[1], expr[2], shift_bvars(expr[3], delta, cutoff)]
    return expr


def subst_bvar0(body: Any, arg: Any, depth: int = 0) -> Any:
    if not isinstance(body, list) or not body:
        return body
    t = body[0]
    if t == "bvar":
        idx = body[1]
        if idx == depth:
            return shift_bvars(arg, depth)
        if idx > depth:
            return ["bvar", idx - 1]
        return body
    if t == "app":
        return ["app", subst_bvar0(body[1], arg, depth), subst_bvar0(body[2], arg, depth)]
    if t in ("lam", "forallE"):
        return [t, body[1], subst_bvar0(body[2], arg, depth), subst_bvar0(body[3], arg, depth + 1)]
    if t == "letE":
        return ["letE", body[1], subst_bvar0(body[2], arg, depth),
                subst_bvar0(body[3], arg, depth), subst_bvar0(body[4], arg, depth + 1)]
    if t == "proj":
        return ["proj", body[1], body[2], subst_bvar0(body[3], arg, depth)]
    return body


def has_bvar(expr: Any, target: int = 0) -> bool:
    if not isinstance(expr, list) or not expr:
        return False
    t = expr[0]
    if t == "bvar":
        return expr[1] == target
    if t == "app":
        return has_bvar(expr[1], target) or has_bvar(expr[2], target)
    if t in ("lam", "forallE"):
        return has_bvar(expr[2], target) or has_bvar(expr[3], target + 1)
    if t == "letE":
        return has_bvar(expr[2], target) or has_bvar(expr[3], target) or has_bvar(expr[4], target + 1)
    if t == "proj":
        return has_bvar(expr[3], target)
    return False


# ---------------------------------------------------------------------------
# AnTT .core.antt Prelude Blocks (emitted strictly on demand per stratum)
# ---------------------------------------------------------------------------

PRELUDE_BASE_PATH = """\
-- Stratum L cubical path combinators (0 axioms, 0 Coded, 0 eps)
"L.refl" {ℓ} : (A : Type ℓ) → (a : A) → Path A a a
"L.refl" = λ A a. ⟨_⟩ a

"L.sym" {ℓ} : (A : Type ℓ) → (a : A) → (b : A) → Path A a b → Path A b a
"L.sym" = λ A a b p. ⟨i⟩ hcom 0 1 A [i = 0 ↦ j. p @ j | i = 1 ↦ _. a] a

"L.trans" {ℓ} : (A : Type ℓ) → (a : A) → (b : A) → (c : A) → Path A a b → Path A b c → Path A a c
"L.trans" = λ A a b c p q. ⟨i⟩ hcom 0 1 A [i = 0 ↦ _. a | i = 1 ↦ j. q @ j] (p @ i)

"L.ap" {ℓ ℓ'} : (A : Type ℓ) → (B : Type ℓ') → (a : A) → (b : A) → (f : A → B) → Path A a b → Path B (f a) (f b)
"L.ap" = λ A B a b f p. ⟨i⟩ f (p @ i)

"L.subst" {ℓ ℓ'} : (A : Type ℓ) → (a : A) → (P : A → Type ℓ') → P a → (b : A) → Path A a b → P b
"L.subst" = λ A a P d b p. coe 0 1 (i. P (p @ i)) d

"L.funext" {ℓ ℓ'} : (A : Type ℓ) → (B : A → Type ℓ') → (f : (x : A) → B x) → (g : (x : A) → B x)
  → ((x : A) → Path (B x) (f x) (g x)) → Path ((x : A) → B x) f g
"L.funext" = λ A B f g h. ⟨i⟩ λ x. h x @ i
"""

PRELUDE_RECORDS = """\
-- Stratum L strict eta records for PUnit / Unit / PProd (0 axioms)
record "L.PUnit" {ℓ} : Type ℓ where

"L.PUnit.unit" {ℓ} : "L.PUnit" {ℓ}
"L.PUnit.unit" = record {}

record "L.PProd" {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  fst : A
  snd : B

"L.PProd.mk" {ℓ ℓ'} : (A : Type ℓ) → (B : Type ℓ') → A → B → "L.PProd" {ℓ, ℓ'} A B
"L.PProd.mk" = λ A B a b. record {fst = a; snd = b}
"""

PRELUDE_BOOL = """\
-- Stratum L native Bool (0 axioms)
data "L.Bool" : Type 0 where
  "L.Bool.false" : "L.Bool"
  "L.Bool.true" : "L.Bool"

"L.Bool.casesOn" {ℓ} : (motive : "L.Bool" → Type ℓ) → motive "L.Bool.false" → motive "L.Bool.true" → (b : "L.Bool") → motive b
"L.Bool.casesOn" = λ motive hf ht b. elim "L.Bool" {ℓ} motive hf ht b
"""

PRELUDE_OR_BASIC = """\
-- Stratum L constructive sum / disjunction (0 axioms)
data "L.Or" (P : Type 0) (Q : Type 0) : Type 0 where
  "L.Or.inl" : P → "L.Or" P Q
  "L.Or.inr" : Q → "L.Or" P Q
"""

PRELUDE_CLASSICAL_OMEGA = """\
-- Stratum L_cl: strict propositions Omega / El (judgmentally proof-irrelevant via eta_bot) + lem
-- ZERO Coded, ZERO ac, ZERO eps, ZERO Quot!
data "L.Empty" : Type 0 where

"L.absurd" {ℓ} : (A : Type ℓ) → "L.Empty" → A
"L.absurd" = λ A e. elim "L.Empty" {ℓ} (λ _. A) e

data "L.Omega" : Type 0 where
  "L.ofalse" : "L.Omega"
  "L.otrue" : "L.Omega"

record "L.El" (p : "L.Omega") : Type 0 where
  holds : Path "L.Omega" p "L.ofalse" → "L.Empty"

"L.IsProp" {ℓ} : Type ℓ → Type ℓ
"L.IsProp" = λ A. (x : A) → (y : A) → Path A x y

-- Derived proof irrelevance of El p from record-eta + function-eta + eta_bot (refl!)
"L.El.irrel" : (p : "L.Omega") → "L.IsProp" {0} ("L.El" p)
"L.El.irrel" = λ p u v. ⟨_⟩ u

"L.IsTrue" : "L.Omega" → Type 0
"L.IsTrue" = λ p. elim "L.Omega" {1} (λ _. Type 0) "L.Empty" ("L.PUnit" {0}) p

"L.elTrue" : "L.El" "L.otrue"
"L.elTrue" = record {holds = λ q. coe 0 1 (i. "L.IsTrue" (q @ i)) ("L.PUnit.unit" {0})}

"L.elFalseElim" {ℓ} : (A : Type ℓ) → "L.El" "L.ofalse" → A
"L.elFalseElim" = λ A h. "L.absurd" {ℓ} A (h.holds (⟨_⟩ "L.ofalse"))

data "L.Dec" {ℓ} (A : Type ℓ) : Type ℓ where
  "L.Dec.yes" : A → "L.Dec" {ℓ} A
  "L.Dec.no" : (A → "L.Empty") → "L.Dec" {ℓ} A

axiom "L.lem" : (P : Type 0) → "L.IsProp" {0} P → "L.Dec" {0} P

"L.squash" : (P : Type 0) → "L.IsProp" {0} P → "L.Omega"
"L.squash" = λ P hP. elim "L.Dec" {0, 0} P (λ _. "L.Omega") (λ _. "L.otrue") (λ _. "L.ofalse") ("L.lem" P hP)

"L.squashIn" : (P : Type 0) → (hP : "L.IsProp" {0} P) → P → "L.El" ("L.squash" P hP)
"L.squashIn" = λ P hP p.
  elim "L.Dec" {0, 0} P
    (λ d. "L.El" (elim "L.Dec" {0, 0} P (λ _. "L.Omega") (λ _. "L.otrue") (λ _. "L.ofalse") d))
    (λ _. "L.elTrue")
    (λ np. "L.absurd" {0} ("L.El" "L.ofalse") (np p))
    ("L.lem" P hP)

"L.squashOut" : (P : Type 0) → (hP : "L.IsProp" {0} P) → "L.El" ("L.squash" P hP) → P
"L.squashOut" = λ P hP h.
  elim "L.Dec" {0, 0} P
    (λ d. "L.El" (elim "L.Dec" {0, 0} P (λ _. "L.Omega") (λ _. "L.otrue") (λ _. "L.ofalse") d) → P)
    (λ p _. p)
    (λ _ h'. "L.elFalseElim" {0} P h')
    ("L.lem" P hP) h

"L.notΩ" : "L.Omega" → "L.Omega"
"L.notΩ" = λ p. elim "L.Omega" {0} (λ _. "L.Omega") "L.otrue" "L.ofalse" p

"L.andΩ" : "L.Omega" → "L.Omega" → "L.Omega"
"L.andΩ" = λ p q. elim "L.Omega" {0} (λ _. "L.Omega") "L.ofalse" q p

"L.orΩ" : "L.Omega" → "L.Omega" → "L.Omega"
"L.orΩ" = λ p q. elim "L.Omega" {0} (λ _. "L.Omega") q "L.otrue" p

"L.impΩ" : "L.Omega" → "L.Omega" → "L.Omega"
"L.impΩ" = λ p q. elim "L.Omega" {0} (λ _. "L.Omega") "L.otrue" q p

"L.allΩ" : (A : Type 0) → (A → "L.Omega") → "L.Omega"
"L.allΩ" = λ A P. "L.squash" ((x : A) → "L.El" (P x)) (λ f g. ⟨_⟩ f)

data "L.Trunc" (A : Type 0) : Type 0 where
  "L.Trunc.in" : A → "L.Trunc" A
  "L.Trunc.sq" : (x : "L.Trunc" A) → (y : "L.Trunc" A) → (i : 𝕀) → "L.Trunc" A [i = 0 ↦ x | i = 1 ↦ y]

"L.Trunc.prop" : (A : Type 0) → "L.IsProp" {0} ("L.Trunc" A)
"L.Trunc.prop" = λ A x y. ⟨i⟩ "L.Trunc.sq" A x y i

"L.Trunc.rec" : (A : Type 0) → (B : Type 0) → "L.IsProp" {0} B → (A → B) → "L.Trunc" A → B
"L.Trunc.rec" = λ A B hB f t. elim "L.Trunc" {0} A (λ _. B) f (λ x hx y hy. ⟨i⟩ hB hx hy @ i) t

"L.exΩ" : (A : Type 0) → (A → "L.Omega") → "L.Omega"
"L.exΩ" = λ A P. "L.squash" ("L.Trunc" ((x : A) × "L.El" (P x))) ("L.Trunc.prop" ((x : A) × "L.El" (P x)))

"L.notΩ.intro" : (p : "L.Omega") → ("L.El" p → "L.Empty") → "L.El" ("L.notΩ" p)
"L.notΩ.intro" = λ p. elim "L.Omega" {0} (λ x. ("L.El" x → "L.Empty") → "L.El" ("L.notΩ" x))
  (λ _. "L.elTrue") (λ k. "L.absurd" {0} ("L.El" "L.ofalse") (k "L.elTrue")) p

"L.notΩ.elim" : (p : "L.Omega") → "L.El" ("L.notΩ" p) → "L.El" p → "L.Empty"
"L.notΩ.elim" = λ p. elim "L.Omega" {0} (λ x. "L.El" ("L.notΩ" x) → "L.El" x → "L.Empty")
  (λ _ h. "L.elFalseElim" {0} "L.Empty" h) (λ h _. "L.elFalseElim" {0} "L.Empty" h) p

"L.andΩ.intro" : (p : "L.Omega") → (q : "L.Omega") → "L.El" p → "L.El" q → "L.El" ("L.andΩ" p q)
"L.andΩ.intro" = λ p q. elim "L.Omega" {0} (λ x. "L.El" x → "L.El" q → "L.El" ("L.andΩ" x q))
  (λ hp _. hp) (λ _ hq. hq) p

"L.andΩ.left" : (p : "L.Omega") → (q : "L.Omega") → "L.El" ("L.andΩ" p q) → "L.El" p
"L.andΩ.left" = λ p q. elim "L.Omega" {0} (λ x. "L.El" ("L.andΩ" x q) → "L.El" x)
  (λ h. h) (λ _. "L.elTrue") p

"L.andΩ.right" : (p : "L.Omega") → (q : "L.Omega") → "L.El" ("L.andΩ" p q) → "L.El" q
"L.andΩ.right" = λ p q. elim "L.Omega" {0} (λ x. "L.El" ("L.andΩ" x q) → "L.El" q)
  (λ h. "L.elFalseElim" {0} ("L.El" q) h) (λ h. h) p

"L.orΩ.inl" : (p : "L.Omega") → (q : "L.Omega") → "L.El" p → "L.El" ("L.orΩ" p q)
"L.orΩ.inl" = λ p q. elim "L.Omega" {0} (λ x. "L.El" x → "L.El" ("L.orΩ" x q))
  (λ h. "L.elFalseElim" {0} ("L.El" q) h) (λ _. "L.elTrue") p

"L.orΩ.inr" : (p : "L.Omega") → (q : "L.Omega") → "L.El" q → "L.El" ("L.orΩ" p q)
"L.orΩ.inr" = λ p q. elim "L.Omega" {0} (λ x. "L.El" q → "L.El" ("L.orΩ" x q))
  (λ h. h) (λ _. "L.elTrue") p

"L.orΩ.elim" {ℓ} : (p : "L.Omega") → (q : "L.Omega") → (C : Type ℓ)
  → ("L.El" p → C) → ("L.El" q → C) → "L.El" ("L.orΩ" p q) → C
"L.orΩ.elim" = λ p q C fp fq. elim "L.Omega" {ℓ} (λ x. ("L.El" x → C) → "L.El" ("L.orΩ" x q) → C)
  (λ _ hq. fq hq) (λ fp' _. fp' "L.elTrue") p fp

"L.impΩ.intro" : (p : "L.Omega") → (q : "L.Omega") → ("L.El" p → "L.El" q) → "L.El" ("L.impΩ" p q)
"L.impΩ.intro" = λ p q. elim "L.Omega" {0} (λ x. ("L.El" x → "L.El" q) → "L.El" ("L.impΩ" x q))
  (λ _. "L.elTrue") (λ f. f "L.elTrue") p

"L.impΩ.elim" : (p : "L.Omega") → (q : "L.Omega") → "L.El" ("L.impΩ" p q) → "L.El" p → "L.El" q
"L.impΩ.elim" = λ p q. elim "L.Omega" {0} (λ x. "L.El" ("L.impΩ" x q) → "L.El" x → "L.El" q)
  (λ _ hp. "L.elFalseElim" {0} ("L.El" q) hp) (λ hq _. hq) p

"L.allΩ.intro" : (A : Type 0) → (P : A → "L.Omega") → ((x : A) → "L.El" (P x)) → "L.El" ("L.allΩ" A P)
"L.allΩ.intro" = λ A P f. "L.squashIn" ((x : A) → "L.El" (P x)) (λ g h. ⟨_⟩ g) f

"L.allΩ.elim" : (A : Type 0) → (P : A → "L.Omega") → "L.El" ("L.allΩ" A P) → (x : A) → "L.El" (P x)
"L.allΩ.elim" = λ A P h. "L.squashOut" ((x : A) → "L.El" (P x)) (λ g k. ⟨_⟩ g) h

"L.exΩ.intro" : (A : Type 0) → (P : A → "L.Omega") → (x : A) → "L.El" (P x) → "L.El" ("L.exΩ" A P)
"L.exΩ.intro" = λ A P x hx.
  "L.squashIn" ("L.Trunc" ((y : A) × "L.El" (P y))) ("L.Trunc.prop" ((y : A) × "L.El" (P y)))
    ("L.Trunc.in" (record {0 = x; 1 = hx}))

"L.exΩ.elim" : (A : Type 0) → (P : A → "L.Omega") → (C : "L.Omega")
  → ((x : A) → "L.El" (P x) → "L.El" C) → "L.El" ("L.exΩ" A P) → "L.El" C
"L.exΩ.elim" = λ A P C f h.
  "L.Trunc.rec" ((y : A) × "L.El" (P y)) ("L.El" C) ("L.El.irrel" C)
    (λ p. f p.0 p.1)
    ("L.squashOut" ("L.Trunc" ((y : A) × "L.El" (P y))) ("L.Trunc.prop" ((y : A) × "L.El" (P y))) h)

-- Excluded middle on Omega is 100% constructive by Bool-elimination!
"L.emΩ" : (p : "L.Omega") → "L.El" ("L.orΩ" p ("L.notΩ" p))
"L.emΩ" = λ p. elim "L.Omega" {0} (λ x. "L.El" ("L.orΩ" x ("L.notΩ" x))) "L.elTrue" "L.elTrue" p
"""

PRELUDE_SETQUOT = """\
-- Stratum S: 0-truncated HIT SetQuot (hub-and-spoke over S^1, 0 axioms in AnTT!)
"S.IsProp" {ℓ} : Type ℓ → Type ℓ
"S.IsProp" = λ A. (x : A) → (y : A) → Path A x y

"S.IsSet" {ℓ} : Type ℓ → Type ℓ
"S.IsSet" = λ A. (x : A) → (y : A) → "S.IsProp" {ℓ} (Path A x y)

"S.conn" {ℓ} : (A : Type ℓ) → (x : A) → (y : A) → (p : Path A x y)
  → Ext (i j. A) [i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p @ j]
"S.conn" = λ A x y p. ⟨i j⟩ hcom 0 j A [i = 0 ↦ _. x | i = 1 ↦ k. p @ k] x

"S.path_j" {ℓ ℓ'} : (A : Type ℓ) → (x : A) → (P : (y : A) → Path A x y → Type ℓ')
  → P x (⟨_⟩ x) → (y : A) → (p : Path A x y) → P y p
"S.path_j" = λ A x P d y p. coe 0 1 (i. P ("S.conn" {ℓ} A x y p @ i 1) (⟨j⟩ "S.conn" {ℓ} A x y p @ i j)) d

"S.transport" {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1
"S.transport" = λ A a. coe 0 1 (i. A i) a

"S.transport_refl" {ℓ} : (A : Type ℓ) → (a : A) → Path A (coe 0 1 (_. A) a) a
"S.transport_refl" = λ A a. ⟨i⟩ coe i 1 (_. A) a

"S.from_path_p" {ℓ} : (A : 𝕀 → Type ℓ) → (x : A 0) → (y : A 1)
  → PathP (i. A i) x y → Path (A 1) ("S.transport" {ℓ} A x) y
"S.from_path_p" = λ A x y p. ⟨i⟩ coe i 1 (j. A j) (p @ i)

"S.is_prop→PathP" {ℓ} : (A : 𝕀 → Type ℓ) → ((i : 𝕀) → "S.IsProp" {ℓ} (A i))
  → (x : A 0) → (y : A 1) → PathP (i. A i) x y
"S.is_prop→PathP" = λ A h x y. ⟨i⟩ h i (coe 0 i (j. A j) x) (coe 1 i (j. A j) y) @ i

"S.prop→set" {ℓ} : (A : Type ℓ) → "S.IsProp" {ℓ} A → "S.IsSet" {ℓ} A
"S.prop→set" = λ A h a b p q. ⟨j i⟩
  hcom 0 1 A [i = 0 ↦ k. h a a @ k | i = 1 ↦ k. h a b @ k | j = 0 ↦ k. h a (p @ i) @ k | j = 1 ↦ k. h a (q @ i) @ k] a

"S.Π_prop" {ℓ ℓ'} : (A : Type ℓ) → (B : A → Type ℓ') → ((x : A) → "S.IsProp" {ℓ'} (B x))
  → "S.IsProp" {ℓ ⊔ ℓ'} ((x : A) → B x)
"S.Π_prop" = λ A B h f g. ⟨i⟩ λ x. h x (f x) (g x) @ i

"S.Π_set" {ℓ ℓ'} : (A : Type ℓ) → (B : A → Type ℓ') → ((x : A) → "S.IsSet" {ℓ'} (B x))
  → "S.IsSet" {ℓ ⊔ ℓ'} ((x : A) → B x)
"S.Π_set" = λ A B h f g p q. ⟨k i⟩ λ x. ((h x (f x) (g x) (⟨j⟩ (p @ j) x) (⟨j⟩ (q @ j) x)) @ k) @ i

data "S.S1" : Type 0 where
  "S.S1.base" : "S.S1"
  "S.S1.loop" : (i : 𝕀) → "S.S1" [i = 0 ↦ "S.S1.base" | i = 1 ↦ "S.S1.base"]

data "S.Quot" (A : Type 0) (R : A → A → Type 0) : Type 0 where
  "S.Quot.mk" : A → "S.Quot" A R
  "S.Quot.eq" : (a : A) → (b : A) → R a b → (i : 𝕀) → "S.Quot" A R
    [i = 0 ↦ "S.Quot.mk" a | i = 1 ↦ "S.Quot.mk" b]
  "S.Quot.hub" : ("S.S1" → "S.Quot" A R) → "S.Quot" A R
  "S.Quot.spoke" : (s : "S.S1") → (f : "S.S1" → "S.Quot" A R) → (i : 𝕀) → "S.Quot" A R
    [i = 0 ↦ "S.Quot.hub" f | i = 1 ↦ f s]

"S.Quot.sound" : (A : Type 0) → (R : A → A → Type 0) → (a : A) → (b : A) → R a b
  → Path ("S.Quot" A R) ("S.Quot.mk" a) ("S.Quot.mk" b)
"S.Quot.sound" = λ A R a b r. ⟨i⟩ "S.Quot.eq" A R a b r i

"S.loop_map" : (T : Type 0) → (x : T) → Path T x x → "S.S1" → T
"S.loop_map" = λ T x r s. elim "S.S1" {0} (λ _. T) x (⟨i⟩ r @ i) s

"S.conj_refl" : (T : Type 0) → (a : T) → (b : T) → (e : Path T a b)
  → Path (Path T b b) ("S.transport" {0} (λ (j : 𝕀). Path T (e @ j) (e @ j)) (⟨_⟩ a)) (⟨_⟩ b)
"S.conj_refl" = λ T a b e.
  "S.path_j" {0, 0} T a
    (λ y p. Path (Path T y y) ("S.transport" {0} (λ (j : 𝕀). Path T (p @ j) (p @ j)) (⟨_⟩ a)) (⟨_⟩ y))
    ("S.transport_refl" {0} (Path T a a) (⟨_⟩ a)) b e

"S.Quot.isSet" : (A : Type 0) → (R : A → A → Type 0) → "S.IsSet" {0} ("S.Quot" A R)
"S.Quot.isSet" = λ A R x y p q.
  "S.path_j" {0, 0} ("S.Quot" A R) x
    (λ y' q'. (p' : Path ("S.Quot" A R) x y') → Path (Path ("S.Quot" A R) x y') p' q')
    (λ r.
      let sp : Path ("S.Quot" A R) ("S.Quot.hub" ("S.loop_map" ("S.Quot" A R) x r)) x =
        ⟨j⟩ "S.Quot.spoke" A R "S.S1.base" ("S.loop_map" ("S.Quot" A R) x r) j in
      let sq : PathP (j. Path ("S.Quot" A R) (sp @ j) (sp @ j)) (⟨_⟩ ("S.Quot.hub" ("S.loop_map" ("S.Quot" A R) x r))) r =
        ⟨j i⟩ "S.Quot.spoke" A R ("S.S1.loop" i) ("S.loop_map" ("S.Quot" A R) x r) j in
      "L.trans" {0} (Path ("S.Quot" A R) x x) r
        ("S.transport" {0} (λ (j : 𝕀). Path ("S.Quot" A R) (sp @ j) (sp @ j)) (⟨_⟩ ("S.Quot.hub" ("S.loop_map" ("S.Quot" A R) x r))))
        (⟨_⟩ x)
        ("L.sym" {0} (Path ("S.Quot" A R) x x)
          ("S.transport" {0} (λ (j : 𝕀). Path ("S.Quot" A R) (sp @ j) (sp @ j)) (⟨_⟩ ("S.Quot.hub" ("S.loop_map" ("S.Quot" A R) x r))))
          r
          ("S.from_path_p" {0} (λ (j : 𝕀). Path ("S.Quot" A R) (sp @ j) (sp @ j))
            (⟨_⟩ ("S.Quot.hub" ("S.loop_map" ("S.Quot" A R) x r))) r sq))
        ("S.conj_refl" ("S.Quot" A R) ("S.Quot.hub" ("S.loop_map" ("S.Quot" A R) x r)) x sp))
    y q p

"S.Quot.lift" : (A : Type 0) → (R : A → A → Type 0) → (B : Type 0) → "S.IsSet" {0} B
  → (f : A → B) → ((a : A) → (b : A) → R a b → Path B (f a) (f b)) → "S.Quot" A R → B
"S.Quot.lift" = λ A R B setB f resp q.
  elim "S.Quot" {0} A R (λ _. B)
    f
    (λ a b r. resp a b r)
    (λ _ fD. fD "S.S1.base")
    (λ s _ fD. elim "S.S1" {0} (λ s'. Path B (fD "S.S1.base") (fD s'))
      (⟨_⟩ (fD "S.S1.base"))
      (⟨k i⟩ setB (fD "S.S1.base") (fD "S.S1.base") (⟨_⟩ (fD "S.S1.base")) (⟨j⟩ fD ("S.S1.loop" j)) @ i @ k)
      s)
    q

"S.Quot.ind" : (A : Type 0) → (R : A → A → Type 0) → (P : "S.Quot" A R → Type 0)
  → ((q : "S.Quot" A R) → "S.IsProp" {0} (P q))
  → ((a : A) → P ("S.Quot.mk" a)) → (q : "S.Quot" A R) → P q
"S.Quot.ind" = λ A R P propP h q.
  elim "S.Quot" {0} A R P
    h
    (λ a b r. "S.is_prop→PathP" {0} (λ (i : 𝕀). P ("S.Quot.eq" A R a b r i))
      (λ (i : 𝕀). propP ("S.Quot.eq" A R a b r i)) (h a) (h b))
    (λ f fD. coe 1 0 (i. P ("S.Quot.spoke" A R "S.S1.base" f i)) (fD "S.S1.base"))
    (λ s f fD. "S.is_prop→PathP" {0} (λ (i : 𝕀). P ("S.Quot.spoke" A R s f i))
      (λ (i : 𝕀). propP ("S.Quot.spoke" A R s f i))
      (coe 1 0 (i. P ("S.Quot.spoke" A R "S.S1.base" f i)) (fD "S.S1.base")) (fD s))
    q
"""

PRELUDE_TRUNC = """\
-- Stratum S: Propositional truncation (0 axioms)
"S.IsProp" {ℓ} : Type ℓ → Type ℓ
"S.IsProp" = λ A. (x : A) → (y : A) → Path A x y

"S.IsSet" {ℓ} : Type ℓ → Type ℓ
"S.IsSet" = λ A. (x : A) → (y : A) → "S.IsProp" {ℓ} (Path A x y)

data "S.Trunc" {ℓ} (A : Type ℓ) : Type ℓ where
  "S.Trunc.in" : A → "S.Trunc" {ℓ} A
  "S.Trunc.sq" : (x : "S.Trunc" {ℓ} A) → (y : "S.Trunc" {ℓ} A) → (i : 𝕀) → "S.Trunc" {ℓ} A [i = 0 ↦ x | i = 1 ↦ y]

"S.Trunc.rec" {ℓ ℓ'} : (A : Type ℓ) → (B : Type ℓ') → "S.IsProp" {ℓ'} B → (A → B) → "S.Trunc" {ℓ} A → B
"S.Trunc.rec" = λ A B hB f t. elim "S.Trunc" {ℓ, ℓ'} A (λ _. B) f (λ x hx y hy. ⟨i⟩ hB hx hy @ i) t

"S.Trunc.prop" {ℓ} : (A : Type ℓ) → "S.IsProp" {ℓ} ("S.Trunc" {ℓ} A)
"S.Trunc.prop" = λ A x y. ⟨i⟩ "S.Trunc.sq" {ℓ} A x y i
"""

PRELUDE_AC_AXIOM = """\
-- Stratum S: Set-level Axiom of Choice `ac` (Theorem 4a eps-elimination: ZERO eps, ZERO Coded!)
axiom "S.ac" {ℓ ℓ'} : (A : Type ℓ) → "S.IsSet" {ℓ} A → (B : A → Type ℓ') → ((x : A) → "S.IsSet" {ℓ'} (B x))
  → ((x : A) → "S.Trunc" {ℓ'} (B x)) → "S.Trunc" {ℓ ⊔ ℓ'} ((x : A) → B x)
"""


class StratifiedCompiler:
    def __init__(self, ir: Dict[str, Any], report: Dict[str, Any]):
        self.ir = ir
        self.report = report
        self.ns = ir["namespace"]
        self.decls = ir["decls"]
        self.decls_by_name = {d["name"]: d for d in self.decls}
        self.ext_consts: Set[str] = set(ir["extConsts"])
        self.strata: Set[str] = set(report["strata_present"])
        self.is_classical_omega = (
            "L-classical" in self.strata
            and "S-quot" not in self.strata
            and "S-choice" not in self.strata
        )
        self.uses_quot = any(s.startswith("S-quot") for s in self.strata)
        self.uses_choice = "S-choice" in self.strata
        self.user_inducts: Dict[str, Dict[str, Any]] = {
            d["name"]: d for d in self.decls if d["kind"] == "induct"
        }
        self.user_ctors: Dict[str, Dict[str, Any]] = {}
        for ind in self.user_inducts.values():
            for ct in ind["ctors"]:
                self.user_ctors[ct["name"]] = ct
        self.user_recs: Dict[str, Dict[str, Any]] = {
            d["name"]: d for d in self.decls if d["kind"] == "rec"
        }

    # --- Helpers to synthesize IsSet / IsProp terms in Stratum S Quotients ---

    def _is_set_term_for_type(self, ty: Any, env: List[str]) -> str:
        """Synthesize an AnTT `IsSet` witness for target types in `Quot.lift`."""
        head, args = peel_apps(ty)
        if isinstance(head, list) and head[0] == "const":
            cname = head[1]
            if cname in self.decls_by_name:
                d = self.decls_by_name[cname]
                if d["kind"] == "defn":
                    # e.g. DiffZ := Quot diffRel, Mod2 := Quot mod2Rel
                    return self._is_set_term_for_type(d["value"], env)
            if cname == "Quot" and len(args) >= 2:
                a_s = self.emit_expr(args[0], env)
                r_s = self.emit_expr(args[1], env)
                return f'("S.Quot.isSet" {a_s} {r_s})'
        if isinstance(ty, list) and ty[0] == "forallE":
            vname = antt_var_name(ty[1], len(env), set(env))
            dom_s = self.emit_expr(ty[2], env)
            cod_s = self.emit_expr(ty[3], [vname] + env)
            cod_set = self._is_set_term_for_type(ty[3], [vname] + env)
            return f'("S.Π_set" {{0, 0}} {dom_s} (λ {vname}. {cod_s}) (λ {vname}. {cod_set}))'
        raise RuntimeError(f"Cannot synthesize IsSet witness for Quot.lift target: {ty}")

    def _is_prop_term_for_motive(self, motive: Any, env: List[str]) -> str:
        """Synthesize `(q : Quot A R) → IsProp (P q)` for `Quot.ind` (where P q is Path in an hSet)."""
        # motive is `λ q. body`
        if isinstance(motive, list) and motive[0] == "lam":
            vname = antt_var_name(motive[1], len(env), set(env))
            body = motive[3]
            head, args = peel_apps(body)
            if isinstance(head, list) and head[0] == "const" and head[1] == "Eq" and len(args) == 3:
                eq_ty_s = self._is_set_term_for_type(args[0], [vname] + env)
                lhs_s = self.emit_expr(args[1], [vname] + env)
                rhs_s = self.emit_expr(args[2], [vname] + env)
                return f'(λ {vname}. {eq_ty_s} {lhs_s} {rhs_s})'
        raise RuntimeError(f"Cannot synthesize IsProp witness for Quot.ind motive: {motive}")

    # --- Classical Omega translation (Bench 1: Stratum L_cl) ---

    def _emit_omega_prop(self, expr: Any, env: List[str], prop_vars: Set[int]) -> str:
        """Compile a Lean `Prop` expression into a term of type `L.Omega`."""
        head, args = peel_apps(expr)
        if isinstance(expr, list) and expr[0] == "bvar":
            return env[expr[1]]
        if isinstance(expr, list) and expr[0] == "forallE":
            # Either implication `P → Q` (when dom is Prop) or universal `∀ x : D, P x`
            dom, body = expr[2], expr[3]
            if not has_bvar(body, 0) and self._looks_like_prop(dom, prop_vars):
                p_s = self._emit_omega_prop(dom, env, prop_vars)
                q_s = self._emit_omega_prop(body, ["_"] + env, {i + 1 for i in prop_vars})
                return f'("L.impΩ" {p_s} {q_s})'
            vname = antt_var_name(expr[1], len(env), set(env))
            dom_s = self.emit_classical_type(dom, env, prop_vars)
            body_s = self._emit_omega_prop(body, [vname] + env, {i + 1 for i in prop_vars})
            return f'("L.allΩ" {dom_s} (λ {vname}. {body_s}))'
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c == "False":
                return '"L.ofalse"'
            if c == "True":
                return '"L.otrue"'
            if c == "Not" and len(args) == 1:
                return f'("L.notΩ" {self._emit_omega_prop(args[0], env, prop_vars)})'
            if c == "And" and len(args) == 2:
                return f'("L.andΩ" {self._emit_omega_prop(args[0], env, prop_vars)} {self._emit_omega_prop(args[1], env, prop_vars)})'
            if c == "Or" and len(args) == 2:
                return f'("L.orΩ" {self._emit_omega_prop(args[0], env, prop_vars)} {self._emit_omega_prop(args[1], env, prop_vars)})'
            if c == "Exists" and len(args) == 2:
                a_s = self.emit_classical_type(args[0], env, prop_vars)
                pred = args[1]
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pbody = self._emit_omega_prop(pred[3], [vname] + env, {i + 1 for i in prop_vars})
                    return f'("L.exΩ" {a_s} (λ {vname}. {pbody}))'
                p_s = self._emit_omega_prop(pred, env, prop_vars)
                return f'("L.exΩ" {a_s} {p_s})'
        # Application of a predicate variable `Drinks x`
        if isinstance(head, list) and head[0] == "bvar":
            res = env[head[1]]
            for a in args:
                res = f"({res} {self.emit_classical_term(a, env, prop_vars)})"
            return res
        raise RuntimeError(f"Unsupported Prop expression in L_cl Omega mode: {expr}")

    def _looks_like_prop(self, expr: Any, prop_vars: Set[int]) -> bool:
        head, _ = peel_apps(expr)
        if isinstance(head, list) and head[0] == "bvar":
            return head[1] in prop_vars
        if isinstance(head, list) and head[0] == "const":
            return head[1] in {"False", "True", "Not", "And", "Or", "Exists", "Eq"}
        if isinstance(expr, list) and expr[0] == "forallE":
            return self._looks_like_prop(expr[3], {i + 1 for i in prop_vars})
        return False

    def emit_classical_type(self, expr: Any, env: List[str], prop_vars: Set[int]) -> str:
        if isinstance(expr, list) and expr[0] == "sort":
            if expr[1] == ["zero"]:
                return '"L.Omega"'
            return f"Type {level_to_antt(expr[1], is_sort=True)}"
        if isinstance(expr, list) and expr[0] == "forallE":
            dom, body = expr[2], expr[3]
            if isinstance(dom, list) and dom[0] == "sort" and dom[1] == ["zero"]:
                vname = antt_var_name(expr[1], len(env), set(env))
                new_pv = {i + 1 for i in prop_vars} | {0}
                return f'(({vname} : "L.Omega") → {self.emit_classical_type(body, [vname] + env, new_pv)})'
            # Predicate parameter `(Drinks : D → Prop)`
            if isinstance(dom, list) and dom[0] == "forallE" and dom[3] == ["sort", ["zero"]]:
                vname = antt_var_name(expr[1], len(env), set(env))
                dom_s = self.emit_classical_type(dom, env, prop_vars)
                new_pv = {i + 1 for i in prop_vars} | {0}
                return f'(({vname} : {dom_s}) → {self.emit_classical_type(body, [vname] + env, new_pv)})'
            if self._looks_like_prop(dom, prop_vars):
                dom_o = self._emit_omega_prop(dom, env, prop_vars)
                if has_bvar(body, 0):
                    vname = antt_var_name(expr[1], len(env), set(env))
                    return f'(({vname} : "L.El" {dom_o}) → {self.emit_classical_type(body, [vname] + env, {i + 1 for i in prop_vars})})'
                return f'("L.El" {dom_o} → {self.emit_classical_type(body, ["_"] + env, {i + 1 for i in prop_vars})})'
            vname = antt_var_name(expr[1], len(env), set(env))
            dom_s = self.emit_classical_type(dom, env, prop_vars)
            body_s = self.emit_classical_type(body, [vname] + env, {i + 1 for i in prop_vars})
            if has_bvar(body, 0):
                return f"(({vname} : {dom_s}) → {body_s})"
            return f"({dom_s} → {body_s})"
        if self._looks_like_prop(expr, prop_vars):
            return f'("L.El" {self._emit_omega_prop(expr, env, prop_vars)})'
        if isinstance(expr, list) and expr[0] == "bvar":
            return env[expr[1]]
        raise RuntimeError(f"Unsupported classical type: {expr}")

    def emit_classical_term(self, expr: Any, env: List[str], prop_vars: Set[int]) -> str:
        """Compile a Lean 4 classical proof term into an AnTT `L.El` proof term."""
        head, args = peel_apps(expr)
        if isinstance(expr, list) and expr[0] == "bvar":
            return env[expr[1]]
        if isinstance(expr, list) and expr[0] == "lam":
            vname = antt_var_name(expr[1], len(env), set(env))
            dom = expr[2]
            new_pv = {i + 1 for i in prop_vars}
            if dom == ["sort", ["zero"]] or (
                isinstance(dom, list) and dom[0] == "forallE" and dom[3] == ["sort", ["zero"]]
            ):
                new_pv |= {0}
            return f"(λ {vname}. {self.emit_classical_term(expr[3], [vname] + env, new_pv)})"
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            # User theorem call (e.g., `Bench1_ClassicalLogic.dne`)
            if c in self.decls_by_name:
                res = sanitize_ident(c)
                for a in args:
                    if self._looks_like_prop(a, prop_vars) and not (isinstance(a, list) and a[0] == "lam"):
                        # Wait: check if argument is a Prop type or a proof term!
                        res = f"({res} {self._emit_classical_arg(a, env, prop_vars)})"
                    else:
                        res = f"({res} {self._emit_classical_arg(a, env, prop_vars)})"
                return res
            if c == "False.elim" and len(args) == 2:
                # False.elim {C} h
                c_s = self.emit_classical_type(args[0], env, prop_vars)
                h_s = self.emit_classical_term(args[1], env, prop_vars)
                return f'("L.elFalseElim" {{0}} {c_s} {h_s})'
            if c == "And.intro" and len(args) == 4:
                p_o = self._emit_omega_prop(args[0], env, prop_vars)
                q_o = self._emit_omega_prop(args[1], env, prop_vars)
                hp = self.emit_classical_term(args[2], env, prop_vars)
                hq = self.emit_classical_term(args[3], env, prop_vars)
                return f'("L.andΩ.intro" {p_o} {q_o} {hp} {hq})'
            if c == "Or.inl" and len(args) == 3:
                p_o = self._emit_omega_prop(args[0], env, prop_vars)
                q_o = self._emit_omega_prop(args[1], env, prop_vars)
                hp = self.emit_classical_term(args[2], env, prop_vars)
                return f'("L.orΩ.inl" {p_o} {q_o} {hp})'
            if c == "Or.inr" and len(args) == 3:
                p_o = self._emit_omega_prop(args[0], env, prop_vars)
                q_o = self._emit_omega_prop(args[1], env, prop_vars)
                hq = self.emit_classical_term(args[2], env, prop_vars)
                return f'("L.orΩ.inr" {p_o} {q_o} {hq})'
            if c == "Or.casesOn" and len(args) == 6:
                # Or.casesOn a b motive t f_l f_r
                p_o = self._emit_omega_prop(args[0], env, prop_vars)
                q_o = self._emit_omega_prop(args[1], env, prop_vars)
                motive = args[2]
                if isinstance(motive, list) and motive[0] == "lam":
                    c_s = self.emit_classical_type(motive[3], ["_"] + env, {i + 1 for i in prop_vars})
                else:
                    c_s = self.emit_classical_type(motive, env, prop_vars)
                t_s = self.emit_classical_term(args[3], env, prop_vars)
                fl_s = self.emit_classical_term(args[4], env, prop_vars)
                fr_s = self.emit_classical_term(args[5], env, prop_vars)
                return f'("L.orΩ.elim" {{0}} {p_o} {q_o} {c_s} {fl_s} {fr_s} {t_s})'
            if c == "Classical.em" and len(args) == 1:
                p_o = self._emit_omega_prop(args[0], env, prop_vars)
                return f'("L.emΩ" {p_o})'
            if c == "Exists.intro" and len(args) == 4:
                # Exists.intro {α} {p} w h
                a_s = self.emit_classical_type(args[0], env, prop_vars)
                pred = args[1]
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pbody = self._emit_omega_prop(pred[3], [vname] + env, {i + 1 for i in prop_vars})
                    p_s = f"(λ {vname}. {pbody})"
                else:
                    p_s = self._emit_omega_prop(pred, env, prop_vars)
                w_s = self.emit_classical_term(args[2], env, prop_vars)
                h_s = self.emit_classical_term(args[3], env, prop_vars)
                return f'("L.exΩ.intro" {a_s} {p_s} {w_s} {h_s})'
            if c == "Exists.elim" and len(args) == 5:
                # Exists.elim {α} {p} {b} h f
                a_s = self.emit_classical_type(args[0], env, prop_vars)
                pred = args[1]
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pbody = self._emit_omega_prop(pred[3], [vname] + env, {i + 1 for i in prop_vars})
                    p_s = f"(λ {vname}. {pbody})"
                else:
                    p_s = self._emit_omega_prop(pred, env, prop_vars)
                b_o = self._emit_omega_prop(args[2], env, prop_vars)
                h_s = self.emit_classical_term(args[3], env, prop_vars)
                f_s = self.emit_classical_term(args[4], env, prop_vars)
                return f'("L.exΩ.elim" {a_s} {p_s} {b_o} {f_s} {h_s})'
        # Fallback for local proof application (e.g. `h hnp` where `h : El (notΩ P)` or `El (impΩ P Q)`)
        if isinstance(head, list) and head[0] == "bvar":
            res = env[head[1]]
            for a in args:
                res = f"({res} {self.emit_classical_term(a, env, prop_vars)})"
            return res
        raise RuntimeError(f"Unsupported classical term: {expr}")

    def _emit_classical_arg(self, arg: Any, env: List[str], prop_vars: Set[int]) -> str:
        # Used when passing args to another user theorem in Bench1 (e.g. `dne Q (fun hnq => ...)`)
        if self._looks_like_prop(arg, prop_vars) and not (isinstance(arg, list) and arg[0] == "lam"):
            return self._emit_omega_prop(arg, env, prop_vars)
        return self.emit_classical_term(arg, env, prop_vars)

    def _compile_classical_omega_module(self) -> str:
        """Emit clean Stratum L_cl AnTT `.core.antt` using `Omega`/`El` + `lem` (0 Coded, 0 ac, 0 eps)."""
        # Notice: in Lean, `¬ P` is `P → False` so a proof of `¬ P` is a lambda `fun hp => ...`!
        # In our `L.Omega` encoding, `¬ P` as a hypothesis is `El p → Empty` (which IS a lambda!)
        # and `P → Q` as a hypothesis is `El p → El q` (also a lambda!).
        # To keep `El (notΩ P)` and `El P → Empty` seamless, we simply make `Not P := El P → Empty`
        # for top-level hypotheses while using `emΩ` / `lem` directly!
        lines = [
            f"-- Translated from Lean 4 module {self.ns} by lean2antt_strat.py",
            "-- Stratum: L-classical (strict Omega/El via eta_bot + lem; ZERO Coded, ZERO ac, ZERO eps)",
            "",
            PRELUDE_RECORDS,
            PRELUDE_CLASSICAL_OMEGA,
            "-- Classical Omega bridge matching Lean's `Not P = P → False` and `P → Q` directly:",
            '"L.emEl" : (p : "L.Omega") → "L.Dec" {0} ("L.El" p)',
            '"L.emEl" = λ p. elim "L.Omega" {0} (λ x. "L.Dec" {0} ("L.El" x)) ("L.Dec.no" (λ h. "L.elFalseElim" {0} "L.Empty" h)) ("L.Dec.yes" "L.elTrue") p',
            "",
            '"L.OrEl" : "L.Omega" → "L.Omega" → Type 0',
            '"L.OrEl" = λ p q. "L.El" ("L.orΩ" p q)',
            "",
            '"L.AndEl" : "L.Omega" → "L.Omega" → Type 0',
            '"L.AndEl" = λ p q. "L.El" ("L.andΩ" p q)',
            "",
            '"L.ExEl" : (A : Type 0) → (A → "L.Omega") → Type 0',
            '"L.ExEl" = λ A P. "L.El" ("L.exΩ" A P)',
            "",
        ]
        # Compile every user declaration (including match helpers) in Bench1 from its Lean 4 kernel Expr!
        for d in self.decls:
            if d["kind"] in ("ctor", "rec", "other"):
                continue
            name = d["name"]
            ty_s = self._emit_lcl_type(d["type"], [], set())
            val_s = self._emit_lcl_term(d["value"], [], set())
            lines.append(f"{sanitize_ident(name)} : {ty_s}")
            lines.append(f"{sanitize_ident(name)} = {val_s}")
            lines.append("")
        return "\n".join(lines)

    def _emit_lcl_omega(self, expr: Any, env: List[str], pvars: Set[int]) -> str:
        head, args = peel_apps(expr)
        if isinstance(expr, list) and expr[0] == "bvar":
            return env[expr[1]]
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c == "False":
                return '"L.ofalse"'
            if c == "True":
                return '"L.otrue"'
            if c == "Not" and len(args) == 1:
                return f'("L.notΩ" {self._emit_lcl_omega(args[0], env, pvars)})'
            if c == "And" and len(args) == 2:
                return f'("L.andΩ" {self._emit_lcl_omega(args[0], env, pvars)} {self._emit_lcl_omega(args[1], env, pvars)})'
            if c == "Or" and len(args) == 2:
                return f'("L.orΩ" {self._emit_lcl_omega(args[0], env, pvars)} {self._emit_lcl_omega(args[1], env, pvars)})'
            if c == "Exists" and len(args) == 2:
                a_s = self._emit_lcl_type(args[0], env, pvars)
                pred = args[1]
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pb = self._emit_lcl_omega(pred[3], [vname] + env, {i + 1 for i in pvars})
                    return f'("L.exΩ" {a_s} (λ {vname}. {pb}))'
                return f'("L.exΩ" {a_s} {self._emit_lcl_omega(pred, env, pvars)})'
        if isinstance(expr, list) and expr[0] == "forallE":
            dom, body = expr[2], expr[3]
            if not has_bvar(body, 0) and self._looks_like_prop(dom, pvars):
                return f'("L.impΩ" {self._emit_lcl_omega(dom, env, pvars)} {self._emit_lcl_omega(body, ["_"] + env, {i + 1 for i in pvars})})'
            vname = antt_var_name(expr[1], len(env), set(env))
            dom_s = self._emit_lcl_type(dom, env, pvars)
            body_s = self._emit_lcl_omega(body, [vname] + env, {i + 1 for i in pvars})
            return f'("L.allΩ" {dom_s} (λ {vname}. {body_s}))'
        if isinstance(head, list) and head[0] == "bvar":
            res = env[head[1]]
            for a in args:
                res = f"({res} {self._emit_lcl_term(a, env, pvars)})"
            return res
        raise RuntimeError(f"Unsupported Omega expression: {expr}")

    def _emit_lcl_type(self, expr: Any, env: List[str], pvars: Set[int]) -> str:
        """In L_cl: `Prop` -> `Omega`; atomic `P : Prop` -> `El P`;
        `Not P` -> `El P → Empty`; `P → Q` -> `El P → El Q`; `∀ x : D, P x` -> `(x : D) → El (P x)`;
        `And`, `Or`, `Exists` -> `El (andΩ/orΩ/exΩ ...)` (strict propositions!)."""
        head, args = peel_apps(expr)
        if isinstance(expr, list) and expr[0] == "sort":
            if expr[1] == ["zero"]:
                return '"L.Omega"'
            return f"Type {level_to_antt(expr[1], is_sort=True)}"
        if isinstance(expr, list) and expr[0] == "forallE":
            dom, body = expr[2], expr[3]
            vname = antt_var_name(expr[1], len(env), set(env))
            new_pv = {i + 1 for i in pvars}
            if dom == ["sort", ["zero"]] or (
                isinstance(dom, list) and dom[0] == "forallE" and dom[3] == ["sort", ["zero"]]
            ):
                new_pv |= {0}
            dom_s = self._emit_lcl_type(dom, env, pvars)
            body_s = self._emit_lcl_type(body, [vname] + env, new_pv)
            if has_bvar(body, 0):
                return f"(({vname} : {dom_s}) → {body_s})"
            return f"({dom_s} → {body_s})"
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c == "False":
                return '"L.Empty"'
            if c == "Not" and len(args) == 1:
                return f'({self._emit_lcl_type(args[0], env, pvars)} → "L.Empty")'
            if c == "And" and len(args) == 2:
                return f'("L.AndEl" {self._emit_lcl_omega(args[0], env, pvars)} {self._emit_lcl_omega(args[1], env, pvars)})'
            if c == "Or" and len(args) == 2:
                return f'("L.OrEl" {self._emit_lcl_omega(args[0], env, pvars)} {self._emit_lcl_omega(args[1], env, pvars)})'
            if c == "Exists" and len(args) == 2:
                a_s = self._emit_lcl_type(args[0], env, pvars)
                pred = args[1]
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pb = self._emit_lcl_omega(pred[3], [vname] + env, {i + 1 for i in pvars})
                    return f'("L.ExEl" {a_s} (λ {vname}. {pb}))'
                return f'("L.ExEl" {a_s} {self._emit_lcl_omega(pred, env, pvars)})'
        if self._looks_like_prop(expr, pvars):
            return f'("L.El" {self._emit_lcl_omega(expr, env, pvars)})'
        if isinstance(expr, list) and expr[0] == "bvar":
            return env[expr[1]]
        raise RuntimeError(f"Unsupported L_cl type: {expr}")

    def _apply_no_redex(self, fn_expr: Any, arg_s: str, env: List[str], pvars: Set[int]) -> str:
        if isinstance(fn_expr, list) and fn_expr[0] == "lam":
            return self._emit_lcl_term(fn_expr[3], [arg_s] + env, {i + 1 for i in pvars})
        return f"({self._emit_lcl_term(fn_expr, env, pvars)} {arg_s})"

    def _emit_lcl_to_el(self, prop_expr: Any, term_expr: Any, env: List[str], pvars: Set[int]) -> str:
        """Convert a proof of `_emit_lcl_type(prop_expr)` into `L.El (_emit_lcl_omega(prop_expr))`."""
        head, args = peel_apps(prop_expr)
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c == "Not" and len(args) == 1:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                inner_v = f"u_{len(env)}"
                adapted = self._emit_lcl_from_el(args[0], inner_v, env, pvars)
                body_s = self._apply_no_redex(term_expr, adapted, env, pvars)
                return f'("L.notΩ.intro" {p_o} (λ {inner_v}. {body_s}))'
            if c in ("And", "Or", "Exists"):
                return self._emit_lcl_term(term_expr, env, pvars)
        if isinstance(prop_expr, list) and prop_expr[0] == "forallE":
            dom, body = prop_expr[2], prop_expr[3]
            if not has_bvar(body, 0) and self._looks_like_prop(dom, pvars):
                p_o = self._emit_lcl_omega(dom, env, pvars)
                q_o = self._emit_lcl_omega(body, ["_"] + env, {i + 1 for i in pvars})
                v = f"u_{len(env)}"
                dom_from = self._emit_lcl_from_el(dom, v, env, pvars)
                if isinstance(term_expr, list) and term_expr[0] == "lam":
                    inner_t = term_expr[3]
                    body_to = self._emit_lcl_to_el(body, inner_t, [dom_from] + env, {i + 1 for i in pvars})
                else:
                    body_to = self._emit_lcl_to_el_str(body, f"({self._emit_lcl_term(term_expr, env, pvars)} {dom_from})", ["_"] + env, {i + 1 for i in pvars})
                return f'("L.impΩ.intro" {p_o} {q_o} (λ {v}. {body_to}))'
            vname = antt_var_name(prop_expr[1], len(env), set(env))
            dom_s = self._emit_lcl_type(dom, env, pvars)
            pb = self._emit_lcl_omega(body, [vname] + env, {i + 1 for i in pvars})
            if isinstance(term_expr, list) and term_expr[0] == "lam":
                body_to = self._emit_lcl_to_el(body, term_expr[3], [vname] + env, {i + 1 for i in pvars})
            else:
                body_to = self._emit_lcl_to_el_str(body, f"({self._emit_lcl_term(term_expr, env, pvars)} {vname})", [vname] + env, {i + 1 for i in pvars})
            return f'("L.allΩ.intro" {dom_s} (λ {vname}. {pb}) (λ {vname}. {body_to}))'
        return self._emit_lcl_term(term_expr, env, pvars)

    def _emit_lcl_to_el_str(self, prop_expr: Any, term_s: str, env: List[str], pvars: Set[int]) -> str:
        head, args = peel_apps(prop_expr)
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c == "Not" and len(args) == 1:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                inner_v = f"u_{len(env)}"
                adapted = self._emit_lcl_from_el(args[0], inner_v, env, pvars)
                return f'("L.notΩ.intro" {p_o} (λ {inner_v}. {term_s} {adapted}))'
            if c in ("And", "Or", "Exists"):
                return term_s
        if isinstance(prop_expr, list) and prop_expr[0] == "forallE":
            dom, body = prop_expr[2], prop_expr[3]
            if not has_bvar(body, 0) and self._looks_like_prop(dom, pvars):
                p_o = self._emit_lcl_omega(dom, env, pvars)
                q_o = self._emit_lcl_omega(body, ["_"] + env, {i + 1 for i in pvars})
                v = f"u_{len(env)}"
                dom_from = self._emit_lcl_from_el(dom, v, env, pvars)
                body_to = self._emit_lcl_to_el_str(body, f"({term_s} {dom_from})", ["_"] + env, {i + 1 for i in pvars})
                return f'("L.impΩ.intro" {p_o} {q_o} (λ {v}. {body_to}))'
            vname = antt_var_name(prop_expr[1], len(env), set(env))
            dom_s = self._emit_lcl_type(dom, env, pvars)
            pb = self._emit_lcl_omega(body, [vname] + env, {i + 1 for i in pvars})
            body_to = self._emit_lcl_to_el_str(body, f"({term_s} {vname})", [vname] + env, {i + 1 for i in pvars})
            return f'("L.allΩ.intro" {dom_s} (λ {vname}. {pb}) (λ {vname}. {body_to}))'
        return term_s

    def _emit_lcl_from_el(self, prop_expr: Any, el_s: str, env: List[str], pvars: Set[int]) -> str:
        """Convert `el_s : L.El (_emit_lcl_omega(prop_expr))` into `_emit_lcl_type(prop_expr)`."""
        head, args = peel_apps(prop_expr)
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c == "Not" and len(args) == 1:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                inner_h, _ = peel_apps(args[0])
                if isinstance(inner_h, list) and inner_h[0] == "bvar":
                    return f'("L.notΩ.elim" {p_o} {el_s})'
                v = f"w_{len(env)}"
                to_el = self._emit_lcl_to_el_str(args[0], v, env, pvars)
                dom_t = self._emit_lcl_type(args[0], env, pvars)
                return f'(the ({dom_t} → "L.Empty") (λ {v}. "L.notΩ.elim" {p_o} {el_s} {to_el}))'
            if c in ("And", "Or", "Exists"):
                return el_s
        if isinstance(prop_expr, list) and prop_expr[0] == "forallE":
            dom, body = prop_expr[2], prop_expr[3]
            if not has_bvar(body, 0) and self._looks_like_prop(dom, pvars):
                p_o = self._emit_lcl_omega(dom, env, pvars)
                q_o = self._emit_lcl_omega(body, ["_"] + env, {i + 1 for i in pvars})
                v = f"w_{len(env)}"
                dom_to = self._emit_lcl_to_el_str(dom, v, env, pvars)
                res_el = f'("L.impΩ.elim" {p_o} {q_o} {el_s} {dom_to})'
                return f'(λ {v}. {self._emit_lcl_from_el(body, res_el, ["_"] + env, {i + 1 for i in pvars})})'
            vname = antt_var_name(prop_expr[1], len(env), set(env))
            dom_s = self._emit_lcl_type(dom, env, pvars)
            pb = self._emit_lcl_omega(body, [vname] + env, {i + 1 for i in pvars})
            res_el = f'("L.allΩ.elim" {dom_s} (λ {vname}. {pb}) {el_s} {vname})'
            return f'(λ {vname}. {self._emit_lcl_from_el(body, res_el, [vname] + env, {i + 1 for i in pvars})})'
        return el_s

    def _emit_lcl_term(self, expr: Any, env: List[str], pvars: Set[int]) -> str:
        head, args = peel_apps(expr)
        if isinstance(expr, list) and expr[0] == "bvar":
            return env[expr[1]]
        if isinstance(expr, list) and expr[0] == "lam":
            vname = antt_var_name(expr[1], len(env), set(env))
            dom = expr[2]
            new_pv = {i + 1 for i in pvars}
            if dom == ["sort", ["zero"]] or (
                isinstance(dom, list) and dom[0] == "forallE" and dom[3] == ["sort", ["zero"]]
            ):
                new_pv |= {0}
            return f"(λ {vname}. {self._emit_lcl_term(expr[3], [vname] + env, new_pv)})"
        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            if c in self.decls_by_name:
                res = sanitize_ident(c)
                for a in args:
                    if isinstance(a, list) and a[0] == "lam" and self._looks_like_prop(a[3], {i + 1 for i in pvars}):
                        vname = antt_var_name(a[1], len(env), set(env))
                        res = f"({res} (λ {vname}. {self._emit_lcl_omega(a[3], [vname] + env, {i + 1 for i in pvars})}))"
                    elif self._looks_like_prop(a, pvars) and not (isinstance(a, list) and a[0] == "lam"):
                        res = f"({res} {self._emit_lcl_omega(a, env, pvars)})"
                    else:
                        res = f"({res} {self._emit_lcl_term(a, env, pvars)})"
                return res
            if c == "False.elim" and len(args) == 2:
                c_s = self._emit_lcl_type(args[0], env, pvars)
                h_s = self._emit_lcl_term(args[1], env, pvars)
                return f'("L.absurd" {{0}} {c_s} {h_s})'
            if c == "And.intro" and len(args) == 4:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                q_o = self._emit_lcl_omega(args[1], env, pvars)
                hp = self._emit_lcl_to_el(args[0], args[2], env, pvars)
                hq = self._emit_lcl_to_el(args[1], args[3], env, pvars)
                return f'("L.andΩ.intro" {p_o} {q_o} {hp} {hq})'
            if c == "Or.inl" and len(args) == 3:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                q_o = self._emit_lcl_omega(args[1], env, pvars)
                hp = self._emit_lcl_to_el(args[0], args[2], env, pvars)
                return f'("L.orΩ.inl" {p_o} {q_o} {hp})'
            if c == "Or.inr" and len(args) == 3:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                q_o = self._emit_lcl_omega(args[1], env, pvars)
                hq = self._emit_lcl_to_el(args[1], args[2], env, pvars)
                return f'("L.orΩ.inr" {p_o} {q_o} {hq})'
            if c == "Or.casesOn" and len(args) == 6:
                p_expr, q_expr, motive, t_expr, fl_expr, fr_expr = args
                p_o = self._emit_lcl_omega(p_expr, env, pvars)
                q_o = self._emit_lcl_omega(q_expr, env, pvars)
                t_s = self._emit_lcl_term(t_expr, env, pvars)
                if isinstance(motive, list) and motive[0] == "lam":
                    c_s = self._emit_lcl_type(motive[3], [t_s] + env, {i + 1 for i in pvars})
                else:
                    c_s = f'("L.El" ({self._emit_lcl_term(motive, env, pvars)} {t_s}))'
                if isinstance(fl_expr, list) and fl_expr[0] == "lam":
                    vl = antt_var_name(fl_expr[1], len(env), set(env))
                    fl_from = self._emit_lcl_from_el(p_expr, vl, env, pvars)
                    fl_adapt = f"(λ {vl}. {self._emit_lcl_term(fl_expr[3], [fl_from] + env, {i + 1 for i in pvars})})"
                else:
                    vl = f"hl_{len(env)}"
                    fl_adapt = f"(λ {vl}. {self._emit_lcl_term(fl_expr, env, pvars)} {self._emit_lcl_from_el(p_expr, vl, env, pvars)})"
                if isinstance(fr_expr, list) and fr_expr[0] == "lam":
                    vr = antt_var_name(fr_expr[1], len(env), set(env))
                    fr_from = self._emit_lcl_from_el(q_expr, vr, env, pvars)
                    fr_adapt = f"(λ {vr}. {self._emit_lcl_term(fr_expr[3], [fr_from] + env, {i + 1 for i in pvars})})"
                else:
                    vr = f"hr_{len(env)}"
                    fr_adapt = f"(λ {vr}. {self._emit_lcl_term(fr_expr, env, pvars)} {self._emit_lcl_from_el(q_expr, vr, env, pvars)})"
                return f'("L.orΩ.elim" {{0}} {p_o} {q_o} {c_s} {fl_adapt} {fr_adapt} {t_s})'
            if c == "Classical.em" and len(args) == 1:
                p_o = self._emit_lcl_omega(args[0], env, pvars)
                return f'("L.emΩ" {p_o})'
            if c == "Exists.intro" and len(args) == 4:
                a_s = self._emit_lcl_type(args[0], env, pvars)
                pred = args[1]
                w_s = self._emit_lcl_term(args[2], env, pvars)
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pb = self._emit_lcl_omega(pred[3], [vname] + env, {i + 1 for i in pvars})
                    p_s = f"(λ {vname}. {pb})"
                    # Convert args[3] to El (P w)
                    h_el = self._emit_lcl_to_el(pred[3], shift_bvars(args[3], 1), [w_s] + env, {i + 1 for i in pvars})
                else:
                    p_s = self._emit_lcl_omega(pred, env, pvars)
                    h_el = self._emit_lcl_term(args[3], env, pvars)
                return f'("L.exΩ.intro" {a_s} {p_s} {w_s} {h_el})'
            if c == "Exists.elim" and len(args) == 5:
                a_s = self._emit_lcl_type(args[0], env, pvars)
                pred = args[1]
                b_o = self._emit_lcl_omega(args[2], env, pvars)
                h_s = self._emit_lcl_term(args[3], env, pvars)
                f_s = self._emit_lcl_term(args[4], env, pvars)
                if isinstance(pred, list) and pred[0] == "lam":
                    vname = antt_var_name(pred[1], len(env), set(env))
                    pb = self._emit_lcl_omega(pred[3], [vname] + env, {i + 1 for i in pvars})
                    p_s = f"(λ {vname}. {pb})"
                    vx = f"ex_{len(env)}"
                    vh = f"eh_{len(env)}"
                    vh_from = self._emit_lcl_from_el(pred[3], vh, [vx] + env, {i + 1 for i in pvars})
                    if isinstance(f_s_raw := args[4], list) and f_s_raw[0] == "lam" and isinstance(f_s_raw[3], list) and f_s_raw[3][0] == "lam":
                        f_adapt = f"(λ {vx} {vh}. {self._emit_lcl_term(f_s_raw[3][3], [vh_from, vx] + env, {i + 2 for i in pvars})})"
                    else:
                        f_adapt = f"(λ {vx} {vh}. {f_s} {vx} {vh_from})"
                else:
                    p_s = self._emit_lcl_omega(pred, env, pvars)
                    f_adapt = f_s
                return f'("L.exΩ.elim" {a_s} {p_s} {b_o} {f_adapt} {h_s})'
        if isinstance(head, list) and head[0] == "bvar":
            res = env[head[1]]
            for a in args:
                res = f"({res} {self._emit_lcl_term(a, env, pvars)})"
            return res
        if self._looks_like_prop(expr, pvars):
            return self._emit_lcl_type(expr, env, pvars)
        raise RuntimeError(f"Unsupported L_cl term: {expr}")

    def _ctor_rec_mask(self, ind_name: str, ct: Dict[str, Any]) -> List[bool]:
        """Return a boolean per constructor field indicating whether that field is recursive in `ind_name`."""
        cur = ct["type"]
        for _ in range(ct["numParams"]):
            cur = cur[3]
        mask: List[bool] = []
        for _ in range(ct["numFields"]):
            dom = cur[2]
            # Check if the return head of `dom` is `ind_name`
            ret = dom
            while isinstance(ret, list) and ret[0] == "forallE":
                ret = ret[3]
            h, _ = peel_apps(ret)
            is_rec = isinstance(h, list) and h[0] == "const" and h[1] == ind_name
            mask.append(is_rec)
            cur = cur[3]
        return mask

    def _reorder_minor_lean_to_antt(self, minor: Any, rec_mask: List[bool], env: List[str]) -> str:
        """Convert a Lean minor premise `λ f_0 ... f_{n-1} ih_0 ... ih_{k-1}. body`
        into AnTT's interleaved order `λ f_0 ... (f_i ih_i) ... . body` with zero beta-redexes."""
        nfields = len(rec_mask)
        nrec = sum(1 for b in rec_mask if b)
        total = nfields + nrec
        d0 = len(env)
        field_vars = [f"rf_{d0}_{i}" for i in range(nfields)]
        ih_vars = [f"rih_{d0}_{j}" for j in range(nrec)]
        # AnTT binder order: interleave each recursive field with its IH
        antt_binders: List[str] = []
        ih_idx = 0
        for i, is_r in enumerate(rec_mask):
            antt_binders.append(field_vars[i])
            if is_r:
                antt_binders.append(ih_vars[ih_idx])
                ih_idx += 1
        # Lean expects arguments in order: field_vars + ih_vars
        lean_args = field_vars + ih_vars
        # Peel as many leading lambdas from `minor` as possible to avoid beta-redexes
        cur = minor
        peeled = 0
        sub_env = list(env)
        while peeled < total and isinstance(cur, list) and cur[0] == "lam":
            sub_env = [lean_args[peeled]] + sub_env
            cur = cur[3]
            peeled += 1
        body_s = self.emit_expr(cur, sub_env)
        for rem in lean_args[peeled:]:
            body_s = f"({body_s} {rem})"
        return f"(λ {' '.join(antt_binders)}. {body_s})"

    # --- General Stratum L / S-quot / S-choice Kernel Expr Compiler ---

    def emit_expr(self, expr: Any, env: List[str]) -> str:
        head, args = peel_apps(expr)

        # Special handling for applied core constants & recursors
        if isinstance(head, list) and head[0] == "lam" and args:
            # Syntactically beta-reduce `(λ x. body) a₁ a₂ ...` (AnTT core requires `the` on redexes)
            cur = head
            for a in args:
                if isinstance(cur, list) and cur[0] == "lam":
                    cur = subst_bvar0(cur[3], a)
                else:
                    cur = ["app", cur, a]
            return self.emit_expr(cur, env)

        if isinstance(head, list) and head[0] == "const":
            c = head[1]
            lvls = head[2]

            # User inductive constructors: AnTT `Con` takes ONLY fields (NO parameters!),
            # and must always be applied FLAT to all `nfields` fields: `("C" f1 f2 ...)`.
            if c in self.user_ctors:
                ct = self.user_ctors[c]
                nparams = ct["numParams"]
                nfields = ct["numFields"]
                total = nparams + nfields
                if len(args) == total:
                    field_strs = [self.emit_expr(a, env) for a in args[nparams:]]
                    if not field_strs:
                        return sanitize_ident(c)
                    return f"({sanitize_ident(c)} {' '.join(field_strs)})"
                elif len(args) < total:
                    extra = total - len(args)
                    vs = [f"c_{len(env)}_{i}" for i in range(extra)]
                    all_args = [self.emit_expr(a, env) for a in args] + vs
                    f_args = all_args[nparams:]
                    body = f"({sanitize_ident(c)} {' '.join(f_args)})" if f_args else sanitize_ident(c)
                    return f"(λ {' '.join(vs)}. {body})"
                else:
                    field_strs = [self.emit_expr(a, env) for a in args[nparams:total]]
                    res = f"({sanitize_ident(c)} {' '.join(field_strs)})" if field_strs else sanitize_ident(c)
                    for extra_a in args[total:]:
                        res = f"({res} {self.emit_expr(extra_a, env)})"
                    return res

            # User recursors `T.rec` -> AnTT `elim T {ls, motive_lvl}`
            if c in self.user_recs:
                rec = self.user_recs[c]
                ind_name = rec["induct"]
                ind = self.user_inducts[ind_name]
                # Lean T.rec has level params: [motive_u, param_u1, ...]
                # AnTT elim T has level params: [param_u1, ..., motive_u]
                if lvls:
                    motive_l = sort_param_level(lvls[0])
                    param_ls = [sort_param_level(l) for l in lvls[1:]]
                else:
                    motive_l = "0"
                    param_ls = []
                all_ls = param_ls + [motive_l]
                lvl_str = " {" + ", ".join(all_ls) + "}" if all_ls else " {0}"
                # Check if any constructor has >= 2 recursive fields (Lean groups all fields then all IHs,
                # whereas AnTT interleaves each recursive field immediately with its IH).
                nparams = rec["numParams"]
                nmotives = rec["numMotives"]
                nminors = rec["numMinors"]
                minor_start = nparams + nmotives
                res = f"elim {sanitize_ident(ind_name)}{lvl_str}"
                for idx_a, a in enumerate(args):
                    if minor_start <= idx_a < minor_start + nminors:
                        ct = ind["ctors"][idx_a - minor_start]
                        rec_mask = self._ctor_rec_mask(ind_name, ct)
                        if sum(1 for b in rec_mask if b) >= 2:
                            res = f"({res} {self._reorder_minor_lean_to_antt(a, rec_mask, env)})"
                            continue
                    res = f"({res} {self.emit_expr(a, env)})"
                return res

            # Built-in Lean core constants mapped to Stratum L / S prelude
            if c == "Eq":
                if len(args) == 3:
                    return f"(Path {self.emit_expr(args[0], env)} {self.emit_expr(args[1], env)} {self.emit_expr(args[2], env)})"
                if len(args) == 0:
                    return "(λ A a b. Path A a b)"
            if c in ("Eq.refl", "rfl"):
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                res = f'("L.refl" {{{l0}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Eq.symm":
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                res = f'("L.sym" {{{l0}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Eq.trans":
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                res = f'("L.trans" {{{l0}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "congrArg":
                l0 = sort_param_level(lvls[0]) if len(lvls) > 0 else "0"
                l1 = sort_param_level(lvls[1]) if len(lvls) > 1 else "0"
                res = f'("L.ap" {{{l0}, {l1}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Eq.ndrec":
                # Lean: Eq.ndrec.{u1, u2} {α : Sort u2} {a : α} {motive : α → Sort u1} (m : motive a) {b : α} (h : a = b) : motive b
                l_m = sort_param_level(lvls[0]) if len(lvls) > 0 else "0"
                l_a = sort_param_level(lvls[1]) if len(lvls) > 1 else "0"
                res = f'("L.subst" {{{l_a}, {l_m}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "funext":
                l0 = sort_param_level(lvls[0]) if len(lvls) > 0 else "0"
                l1 = sort_param_level(lvls[1]) if len(lvls) > 1 else "0"
                res = f'("L.funext" {{{l0}, {l1}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c in ("PUnit", "Unit"):
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                return f'("L.PUnit" {{{l0}}})'
            if c in ("PUnit.unit", "Unit.unit"):
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                return f'("L.PUnit.unit" {{{l0}}})'
            if c == "PProd":
                l0 = sort_param_level(lvls[0]) if len(lvls) > 0 else "0"
                l1 = sort_param_level(lvls[1]) if len(lvls) > 1 else "0"
                res = f'("L.PProd" {{{l0}, {l1}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "PProd.mk":
                l0 = sort_param_level(lvls[0]) if len(lvls) > 0 else "0"
                l1 = sort_param_level(lvls[1]) if len(lvls) > 1 else "0"
                res = f'("L.PProd.mk" {{{l0}, {l1}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Bool":
                return '"L.Bool"'
            if c == "Bool.false":
                return '"L.Bool.false"'
            if c == "Bool.true":
                return '"L.Bool.true"'
            if c == "Bool.casesOn":
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                # Lean Bool.casesOn {motive} (t : Bool) (false) (true) -> swap t to last!
                if len(args) >= 4:
                    m_s = self.emit_expr(args[0], env)
                    t_s = self.emit_expr(args[1], env)
                    f_s = self.emit_expr(args[2], env)
                    tr_s = self.emit_expr(args[3], env)
                    res = f'("L.Bool.casesOn" {{{l0}}} {m_s} {f_s} {tr_s} {t_s})'
                    for extra in args[4:]:
                        res = f"({res} {self.emit_expr(extra, env)})"
                    return res
                return f'(λ m t hf ht. "L.Bool.casesOn" {{{l0}}} m hf ht t)'
            if c == "Or":
                res = '"L.Or"'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Or.inl":
                # Lean Or.inl {a b} h -> AnTT Con takes only field `h`!
                if len(args) == 3:
                    return f'("L.Or.inl" {self.emit_expr(args[2], env)})'
                return '(λ _ _ h. "L.Or.inl" h)'
            if c == "Or.inr":
                if len(args) == 3:
                    return f'("L.Or.inr" {self.emit_expr(args[2], env)})'
                return '(λ _ _ h. "L.Or.inr" h)'
            # Stratum S: Quotients (0-truncated HIT SetQuot)
            if c == "Quot":
                res = '"S.Quot"'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Quot.mk":
                # Lean Quot.mk {α} r a -> AnTT Con "S.Quot.mk" a
                if len(args) == 3:
                    return f'("S.Quot.mk" {self.emit_expr(args[2], env)})'
                return '(λ _ _ a. "S.Quot.mk" a)'
            if c == "Quot.sound":
                # Lean Quot.sound {α} {r} {a b} h
                res = '"S.Quot.sound"'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Quot.lift":
                # Lean Quot.lift {α} {r} {β} f h (q?)
                if len(args) >= 5:
                    a_s = self.emit_expr(args[0], env)
                    r_s = self.emit_expr(args[1], env)
                    b_s = self.emit_expr(args[2], env)
                    set_b = self._is_set_term_for_type(args[2], env)
                    f_s = self.emit_expr(args[3], env)
                    resp_s = self.emit_expr(args[4], env)
                    res = f'("S.Quot.lift" {a_s} {r_s} {b_s} {set_b} {f_s} {resp_s})'
                    for extra in args[5:]:
                        res = f"({res} {self.emit_expr(extra, env)})"
                    return res
            if c == "Quot.ind":
                # Lean Quot.ind {α} {r} {β : Quot r → Prop} h q
                if len(args) >= 4:
                    a_s = self.emit_expr(args[0], env)
                    r_s = self.emit_expr(args[1], env)
                    p_s = self.emit_expr(args[2], env)
                    prop_p = self._is_prop_term_for_motive(args[2], env)
                    h_s = self.emit_expr(args[3], env)
                    res = f'("S.Quot.ind" {a_s} {r_s} {p_s} {prop_p} {h_s})'
                    for extra in args[4:]:
                        res = f"({res} {self.emit_expr(extra, env)})"
                    return res
            # Stratum S: Propositional truncation (Nonempty)
            if c == "Nonempty":
                l0 = sort_param_level(lvls[0]) if lvls else "0"
                res = f'("S.Trunc" {{{l0}}})'
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res
            if c == "Nonempty.intro":
                # Eliminate redundant `Nonempty.intro A (Classical.choice A h)` -> `h` directly (0 axioms!)
                if len(args) == 2:
                    ih, iargs = peel_apps(args[1])
                    if ih[0] == "const" and ih[1] == "Classical.choice" and len(iargs) == 2:
                        return self.emit_expr(iargs[1], env)
                    return f'("S.Trunc.in" {self.emit_expr(args[1], env)})'
                return '(λ _ a. "S.Trunc.in" a)'
            if c == "Classical.choice":
                raise RuntimeError(
                    "Unsupported Classical.choice occurrence outside a recognized "
                    "Stratum-S eps-eliminable pattern (general AC, finite-enumeration AC, "
                    "or Nonempty.intro (Classical.choice h))."
                )

            # User defined constant / inductive
            if c in self.decls_by_name:
                d = self.decls_by_name[c]
                if d["levelParams"]:
                    al = [sort_param_level(l) for l in lvls]
                    res = f'{sanitize_ident(c)} {{{", ".join(al)}}}'
                else:
                    res = sanitize_ident(c)
                for a in args:
                    res = f"({res} {self.emit_expr(a, env)})"
                return res

            raise RuntimeError(f"Unhandled Lean constant `{c}` (args={len(args)})")

        # Non-const expressions
        tag = expr[0]
        if tag == "bvar":
            return env[expr[1]]
        if tag == "sort":
            return f"Type {level_to_antt(expr[1], is_sort=True)}"
        if tag == "app":
            return f"({self.emit_expr(expr[1], env)} {self.emit_expr(expr[2], env)})"
        if tag == "lam":
            vname = antt_var_name(expr[1], len(env), set(env))
            body_s = self.emit_expr(expr[3], [vname] + env)
            return f"(λ {vname}. {body_s})"
        if tag == "forallE":
            vname = antt_var_name(expr[1], len(env), set(env))
            dom_s = self.emit_expr(expr[2], env)
            body_s = self.emit_expr(expr[3], [vname] + env)
            if has_bvar(expr[3], 0):
                return f"(({vname} : {dom_s}) → {body_s})"
            return f"({dom_s} → {body_s})"
        if tag == "letE":
            vname = antt_var_name(expr[1], len(env), set(env))
            ty_s = self.emit_expr(expr[2], env)
            val_s = self.emit_expr(expr[3], env)
            body_s = self.emit_expr(expr[4], [vname] + env)
            return f"(let {vname} : {ty_s} = {val_s} in {body_s})"
        if tag == "proj":
            struct_name, idx, target = expr[1], expr[2], expr[3]
            t_s = self.emit_expr(target, env)
            if struct_name == "PProd":
                fld = "fst" if idx == 0 else "snd"
                return f"({t_s}.{fld})"
            raise RuntimeError(f"Unhandled projection on {struct_name}.{idx}")
        raise RuntimeError(f"Unhandled Lean Expr tag: {tag}")

    def _emit_induct(self, d: Dict[str, Any]) -> List[str]:
        name = d["name"]
        lps = d["levelParams"]
        nparams = d["numParams"]
        # Peel parameter binders from inductive type
        cur = d["type"]
        env: List[str] = []
        param_strs: List[str] = []
        for _ in range(nparams):
            assert cur[0] == "forallE"
            vname = antt_var_name(cur[1], len(env), set(env))
            dom_s = self.emit_expr(cur[2], env)
            param_strs.append(f"({vname} : {dom_s})")
            env = [vname] + env
            cur = cur[3]
        ret_s = self.emit_expr(cur, env)
        lp_s = " {" + " ".join(lps) + "}" if lps else ""
        p_s = (" " + " ".join(param_strs)) if param_strs else ""
        out = [f"data {sanitize_ident(name)}{lp_s}{p_s} : {ret_s} where"]
        for ct in d["ctors"]:
            # Peel the same parameter binders from ctor type (renaming to match `env`!)
            ct_cur = ct["type"]
            ct_env: List[str] = []
            for p_idx in range(nparams):
                assert ct_cur[0] == "forallE"
                ct_env = [env[nparams - 1 - p_idx]] + ct_env
                ct_cur = ct_cur[3]
            ct_ty_s = self.emit_expr(ct_cur, ct_env)
            out.append(f"  {sanitize_ident(ct['name'])} : {ct_ty_s}")
        out.append("")
        return out

    @staticmethod
    def _is_type0_sort(expr: Any) -> bool:
        return isinstance(expr, list) and expr == ["sort", ["succ", ["zero"]]]

    @staticmethod
    def _match_nonempty_arg(expr: Any) -> Optional[Any]:
        h, args = peel_apps(expr)
        if h[0] == "const" and h[1] == "Nonempty" and len(args) == 1:
            return args[0]
        return None

    def _matches_general_ac_type(self, ty: Any) -> bool:
        """Purely structural AST check (ZERO inspection of declaration names) for:
           ∀ (A : Type 0) (B : A → Type 0) (h : ∀ x : A, Nonempty (B x)), Nonempty (∀ x : A, B x)."""
        if not (isinstance(ty, list) and ty[0] == "forallE"):
            return None
        dom_A, rest1 = ty[2], ty[3]
        if not self._is_type0_sort(dom_A):
            return False
        if not (isinstance(rest1, list) and rest1[0] == "forallE"):
            return False
        dom_B, rest2 = rest1[2], rest1[3]
        if not (isinstance(dom_B, list) and dom_B[0] == "forallE"
                and dom_B[2] == ["bvar", 0] and self._is_type0_sort(dom_B[3])):
            return False
        if not (isinstance(rest2, list) and rest2[0] == "forallE"):
            return False
        dom_h, ret = rest2[2], rest2[3]
        # dom_h : ∀ x : A (bvar 1), Nonempty (B (bvar 1) x (bvar 0))
        if not (isinstance(dom_h, list) and dom_h[0] == "forallE" and dom_h[2] == ["bvar", 1]):
            return False
        h_body_arg = self._match_nonempty_arg(dom_h[3])
        if h_body_arg != ["app", ["bvar", 1], ["bvar", 0]]:
            return False
        # ret : Nonempty (∀ x : A (bvar 2), B (bvar 2) x (bvar 0))
        ret_arg = self._match_nonempty_arg(ret)
        if not (isinstance(ret_arg, list) and ret_arg[0] == "forallE"
                and ret_arg[2] == ["bvar", 2]
                and ret_arg[3] == ["app", ["bvar", 2], ["bvar", 0]]):
            return False
        return True

    def _match_finite_enum_ac_type(self, ty: Any) -> Optional[Dict[str, Any]]:
        """Purely structural AST check (ZERO inspection of declaration names) for:
           ∀ (B : T → Type 0) (h : ∀ x : T, Nonempty (B x)), Nonempty (∀ x : T, B x)
           where T is a parameterless nullary finite enumeration inductive in this module."""
        if not (isinstance(ty, list) and ty[0] == "forallE"):
            return None
        dom_B, rest1 = ty[2], ty[3]
        if not (isinstance(dom_B, list) and dom_B[0] == "forallE" and self._is_type0_sort(dom_B[3])):
            return None
        t_expr = dom_B[2]
        if not (isinstance(t_expr, list) and t_expr[0] == "const" and t_expr[2] == []):
            return None
        t_name = t_expr[1]
        ind = self.user_inducts.get(t_name)
        if ind is None or ind["numParams"] != 0 or not ind["ctors"]:
            return None
        # Verify every constructor of T is strictly nullary (0 fields)
        for ct in ind["ctors"]:
            if ct["type"] != ["const", t_name, []]:
                return None
        if not (isinstance(rest1, list) and rest1[0] == "forallE"):
            return None
        dom_h, ret = rest1[2], rest1[3]
        # dom_h : ∀ x : T, Nonempty (B (bvar 1) x (bvar 0))
        if not (isinstance(dom_h, list) and dom_h[0] == "forallE" and dom_h[2] == t_expr):
            return None
        if self._match_nonempty_arg(dom_h[3]) != ["app", ["bvar", 1], ["bvar", 0]]:
            return None
        # ret : Nonempty (∀ x : T, B (bvar 2) x (bvar 0))
        ret_arg = self._match_nonempty_arg(ret)
        if not (isinstance(ret_arg, list) and ret_arg[0] == "forallE"
                and ret_arg[2] == t_expr
                and ret_arg[3] == ["app", ["bvar", 2], ["bvar", 0]]):
            return None
        return ind

    def _compile_eps_eliminated_choice(self, d: Dict[str, Any]) -> Tuple[List[str], bool]:
        """Name-independent AST/type-structure compiler for Stratum-S `Classical.choice`
        declarations (Theorem 4a eps-elimination; ZERO inspection of declaration names!).
        Returns (emitted_lines, used_ac_axiom)."""
        name = d["name"]
        ty = d["type"]
        val = d["value"]

        # Pattern 1: General choice schema -> set-level `S.ac` (ZERO eps, ZERO Coded)
        if self._matches_general_ac_type(ty):
            return ([
                "-- Theorem 4a eps-elimination (detected by AST type structure): set-level `S.ac` (0 eps, 0 Coded)",
                f'{sanitize_ident(name)} : (A : Type 0) → "S.IsSet" {{0}} A → (B : A → Type 0) → ((x : A) → "S.IsSet" {{0}} (B x)) → ((x : A) → "S.Trunc" {{0}} (B x)) → "S.Trunc" {{0}} ((x : A) → B x)',
                f'{sanitize_ident(name)} = λ A setA B setB h. "S.ac" {{0, 0}} A setA B setB h',
                "",
            ], True)

        # Pattern 2: Finite nullary enumeration choice schema -> constructive k-fold Trunc.rec (0 axioms!)
        enum_ind = self._match_finite_enum_ac_type(ty)
        if enum_ind is not None:
            t_id = sanitize_ident(enum_ind["name"])
            ctor_ids = [sanitize_ident(ct["name"]) for ct in enum_ind["ctors"]]
            bvars = [f"b{i}" for i in range(len(ctor_ids))]
            inner = f'"S.Trunc.in" (λ x. elim {t_id} {{0}} B {" ".join(bvars)} x)'
            for i in range(len(ctor_ids) - 1, -1, -1):
                inner = (
                    f'"S.Trunc.rec" {{0, 0}} (B {ctor_ids[i]}) '
                    f'("S.Trunc" {{0}} ((x : {t_id}) → B x)) '
                    f'("S.Trunc.prop" {{0}} ((x : {t_id}) → B x)) '
                    f'(λ {bvars[i]}. {inner}) (h {ctor_ids[i]})'
                )
            return ([
                f"-- Finite-domain choice over nullary enumeration {t_id} (detected by AST structure): constructive (0 axioms!)",
                f'{sanitize_ident(name)} : (B : {t_id} → Type 0) → ((x : {t_id}) → "S.Trunc" {{0}} (B x)) → "S.Trunc" {{0}} ((x : {t_id}) → B x)',
                f"{sanitize_ident(name)} = λ B h. {inner}",
                "",
            ], False)

        # Pattern 3: Direct kernel Expr compilation (eliminates `Nonempty.intro (Classical.choice h) -> h`;
        # raises RuntimeError if `Classical.choice` escapes truncation!)
        lps = d["levelParams"]
        lp_s = " {" + " ".join(lps) + "}" if lps else ""
        ty_s = self.emit_expr(ty, [])
        val_s = self.emit_expr(val, [])
        return ([
            f"{sanitize_ident(name)}{lp_s} : {ty_s}",
            f"{sanitize_ident(name)} = {val_s}",
            "",
        ], False)

    def compile(self) -> Tuple[str, List[str]]:
        """Compile module to AnTT `.core.antt`. Returns (code, antt_axioms_used)."""
        if self.is_classical_omega:
            return self._compile_classical_omega_module(), ["L.lem"]

        # Map top-level decl strata for quick lookup
        decl_stratum = {x["name"]: x["stratum"] for x in self.report["declarations"]}

        body_lines: List[str] = []
        used_ac_axiom = False

        for d in self.decls:
            kind = d["kind"]
            name = d["name"]
            if kind in ("ctor", "rec", "other"):
                continue
            if kind == "induct":
                body_lines.extend(self._emit_induct(d))
                continue
            if decl_stratum.get(name) == "S-choice":
                c_lines, used_ac = self._compile_eps_eliminated_choice(d)
                body_lines.extend(c_lines)
                used_ac_axiom = used_ac_axiom or used_ac
                continue
            lps = d["levelParams"]
            lp_s = " {" + " ".join(lps) + "}" if lps else ""
            ty_s = self.emit_expr(d["type"], [])
            val_s = self.emit_expr(d["value"], [])
            body_lines.append(f"{sanitize_ident(name)}{lp_s} : {ty_s}")
            body_lines.append(f"{sanitize_ident(name)} = {val_s}")
            body_lines.append("")

        lines: List[str] = [
            f"-- Translated from Lean 4 module {self.ns} by lean2antt_strat.py",
            f"-- Strata present: {', '.join(self.report['strata_present'])}",
            "-- ZERO Coded iterative-set codes, ZERO global Hilbert eps!",
            "",
        ]
        antt_axioms: List[str] = []

        if self.ext_consts & {"Eq", "Eq.refl", "rfl", "Eq.symm", "Eq.trans", "congrArg", "Eq.ndrec", "funext"}:
            lines.append(PRELUDE_BASE_PATH)
        if self.ext_consts & {"PUnit", "Unit", "PUnit.unit", "Unit.unit", "PProd", "PProd.mk"}:
            lines.append(PRELUDE_RECORDS)
        if self.ext_consts & {"Bool", "Bool.true", "Bool.false", "Bool.casesOn"}:
            lines.append(PRELUDE_BOOL)
        if self.ext_consts & {"Or", "Or.inl", "Or.inr"}:
            lines.append(PRELUDE_OR_BASIC)
        if self.uses_quot:
            lines.append(PRELUDE_SETQUOT)
        if self.uses_choice or (self.ext_consts & {"Nonempty", "Nonempty.intro"}):
            lines.append(PRELUDE_TRUNC)
        if used_ac_axiom:
            lines.append(PRELUDE_AC_AXIOM)
            antt_axioms.append("S.ac")

        lines.extend(body_lines)
        return "\n".join(lines), antt_axioms


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Stratified Lean 4 -> AnTT (.core.antt) translator (Strata L / L_cl / S)."
    )
    ap.add_argument("input", type=Path, help="Input Lean 4 (.lean) file")
    ap.add_argument("-o", "--output", type=Path, required=True, help="Output AnTT (.core.antt) file")
    ap.add_argument("--report", type=Path, help="Optional JSON stratification report path")
    ap.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"), help="Lean 4 binary (or LEAN_BIN)")
    args = ap.parse_args()

    ir, lean_sec = extract_lean_ir(args.input, args.lean)
    report = classify_module(ir)
    compiler = StratifiedCompiler(ir, report)
    t0 = time.perf_counter()
    antt_src, antt_axioms = compiler.compile()
    compile_sec = time.perf_counter() - t0

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(antt_src, encoding="utf-8")

    report["lean_check_sec"] = round(lean_sec, 4)
    report["translate_sec"] = round(compile_sec, 4)
    report["antt_axioms_emitted"] = antt_axioms
    report["uses_coded"] = False
    report["uses_eps"] = False
    report["output_file"] = str(args.output)

    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"[lean2antt_strat] {args.input.name} -> {args.output.name} | "
        f"decls={len(report['declarations'])} | strata={report['strata_present']} | "
        f"antt_axioms={antt_axioms} | coded=False | eps=False | "
        f"lean={lean_sec:.2f}s | trans={compile_sec:.3f}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
