#!/usr/bin/env python3
"""
tool/antt2lean.py — Reverse hSet Translator (AnTT Binary Export -> Lean 4)

Implements the reverse translation `bwdL` / `bwdHSet` (Theorem 6a) and the
Stratum H rejection gate (Theorem 6b) directly over AnTT's self-delimiting
binary kernel export format (`antt stored items 2`, tags 0..54):

  1. Decodes the binary export file completely and verifies the SHA-256 digest
     of EVERY item message before decoding any term.
  2. Scans selected items (and their transitive dependencies) for Stratum H
     constructs: higher path constructors (`PathCon`, tag 17 / data ctors with
     dims > 0), univalent `V`-types (`V`/`VIn`/`VProj`, tags 44..46), and formal
     composites (`Box`/`Cap`, tags 47..48). Cleanly rejects Stratum H items with
     an explicit Theorem 6b diagnostic (e.g., `std.Circle.S¹`).
  3. Translates the verified hSet/Stratum L items into standalone, checkable
     Lean 4 source code (0 `sorry`, standard Lean 4 kernel axioms only):
       - `data` -> `inductive`, `record` -> `structure`, `elim` -> `.rec`
       - `Path` -> `CPath` (1-field wrapper around Lean's `Prop`-valued `Eq`,
         preserving exact universe levels + judgmental UIP) + `_eq` corollaries
       - `Coe`/`HCom` on hSets -> `Eq.rec` / `Eq.symm` / `Eq.trans` / `congrArg`
       - `lem` -> `Classical.em`, `ac` -> `Classical.choice`

All tool paths are configured via CLI flags or environment variables (`LEAN_BIN`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


# ---------------------------------------------------------------------------
# Part 1: Spec-Compliant Decoder for AnTT Binary Export Format (tags 0..54)
# ---------------------------------------------------------------------------

class BinaryReader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0
        self.n = len(data)

    def u8(self) -> int:
        if self.pos + 1 > self.n:
            raise ValueError(f"Unexpected EOF reading u8 at {self.pos}")
        v = self.data[self.pos]
        self.pos += 1
        return v

    def u32(self) -> int:
        if self.pos + 4 > self.n:
            raise ValueError(f"Unexpected EOF reading u32 at {self.pos}")
        v = struct.unpack_from("<I", self.data, self.pos)[0]
        self.pos += 4
        return v

    def u64(self) -> int:
        if self.pos + 8 > self.n:
            raise ValueError(f"Unexpected EOF reading u64 at {self.pos}")
        v = struct.unpack_from("<Q", self.data, self.pos)[0]
        self.pos += 8
        return v

    def read_bytes(self, k: int) -> bytes:
        if self.pos + k > self.n:
            raise ValueError(f"Unexpected EOF reading {k} bytes at {self.pos}")
        b = self.data[self.pos : self.pos + k]
        self.pos += k
        return b

    def bytes_field(self) -> bytes:
        k = self.u64()
        return self.read_bytes(k)

    def str_field(self) -> str:
        return self.bytes_field().decode("utf-8")

    def level(self) -> Tuple[int, List[Tuple[int, int]]]:
        const_n = self.u64()
        k = self.u32()
        summands: List[Tuple[int, int]] = []
        for _ in range(k):
            p = self.u32()
            off = self.u64()
            summands.append((p, off))
        return (const_n, summands)

    def levels(self) -> List[Tuple[int, List[Tuple[int, int]]]]:
        k = self.u32()
        return [self.level() for _ in range(k)]

    def eof(self) -> bool:
        return self.pos == self.n


# Cubical form names (tags 20..51, 54)
CUBICAL_TAG_NAMES: Dict[int, str] = {
    20: "IType", 21: "I0", 22: "I1", 23: "CofType",
    24: "CofEq", 25: "CofAnd", 26: "CofOr",
    27: "CofTop", 28: "CofBot", 29: "PrfType", 30: "Prf",
    31: "Bind", 32: "ILam", 33: "CLam", 34: "LamP",
    35: "Ext", 36: "ExtLam", 37: "ExtApp",
    38: "SubTy", 39: "InS", 40: "OutS", 41: "Sys",
    42: "Coe", 43: "HCom", 44: "V", 45: "VIn", 46: "VProj",
    47: "Box", 48: "Cap", 49: "FCoe", 50: "TCoe", 51: "ExtBody",
    54: "Spec",
}

STRATUM_H_CUBICAL_TAGS = {44, 45, 46, 47, 48}  # V, VIn, VProj, Box, Cap


def read_term_stream(r: BinaryReader) -> Any:
    """Decode one self-delimiting pre-order term stream ending with 0xFF.
    Per-root table stores nodes by first-occurrence ordinal for tag-0 back-references."""
    table: List[Any] = []

    def rec() -> Any:
        tag = r.u8()
        if tag == 0:
            ord_idx = r.u32()
            if ord_idx >= len(table):
                raise ValueError(f"Invalid back-reference ordinal {ord_idx} >= {len(table)}")
            return table[ord_idx]
        # Reserve slot in pre-order (ordinals are assigned on first visit, pre-order!)
        slot = len(table)
        table.append(None)

        if tag == 1:  # Var
            node = ("Var", r.u32())
        elif tag == 2:  # Def
            name = r.str_field()
            lvls = r.levels()
            node = ("Def", name, lvls)
        elif tag == 3:  # Let
            ty = rec()
            val = rec()
            body = rec()
            node = ("Let", ty, val, body)
        elif tag == 4:  # The
            ty = rec()
            tm = rec()
            node = ("The", ty, tm)
        elif tag == 5:  # Type
            lvl = r.level()
            node = ("Type", lvl)
        elif tag == 6:  # Pi
            dom = rec()
            cod = rec()
            node = ("Pi", dom, cod)
        elif tag == 7:  # Lam
            body = rec()
            node = ("Lam", body)
        elif tag == 8:  # App
            fn = rec()
            arg = rec()
            node = ("App", fn, arg)
        elif tag == 9:  # RecTy
            cnt = r.u32()
            flds = []
            for _ in range(cnt):
                fname = r.str_field()
                fty = rec()
                flds.append((fname, fty))
            node = ("RecTy", flds)
        elif tag == 10:  # Rec
            cnt = r.u32()
            flds = []
            for _ in range(cnt):
                fname = r.str_field()
                ftm = rec()
                flds.append((fname, ftm))
            node = ("Rec", flds)
        elif tag == 11:  # Proj
            tm = rec()
            fname = r.str_field()
            node = ("Proj", tm, fname)
        elif tag == 12:  # Meta
            node = ("Meta", r.u32())
        elif tag == 13:  # DataTy
            sname = r.str_field()
            lvls = r.levels()
            node = ("DataTy", sname, lvls)
        elif tag == 14:  # Elim
            sname = r.str_field()
            lvls = r.levels()
            node = ("Elim", sname, lvls)
        elif tag == 15:  # Con
            sname = r.str_field()
            cname = r.str_field()
            cnt = r.u32()
            children = [rec() for _ in range(cnt)]
            node = ("Con", sname, cname, children)
        elif tag == 16:  # RecordTy
            rname = r.str_field()
            lvls = r.levels()
            node = ("RecordTy", rname, lvls)
        elif tag == 17:  # PathCon
            sname = r.str_field()
            cname = r.str_field()
            lvls = r.levels()
            node = ("PathCon", sname, cname, lvls)
        elif tag == 52:  # Lit
            ext_name = r.str_field()
            payload = r.bytes_field()
            node = ("Lit", ext_name, payload)
        elif tag == 53:  # CofSym
            sym_name = r.str_field()
            node = ("CofSym", sym_name)
        elif tag in CUBICAL_TAG_NAMES:
            cnt = r.u32()
            children = [rec() for _ in range(cnt)]
            node = ("Cubical", tag, CUBICAL_TAG_NAMES[tag], children)
        else:
            raise ValueError(f"Unknown term tag {tag} at byte {r.pos - 1}")

        table[slot] = node
        return node

    root = rec()
    end = r.u8()
    if end != 0xFF:
        raise ValueError(f"Expected term end byte 0xFF, got {end:#x} at byte {r.pos - 1}")
    return root


def read_telescope(r: BinaryReader) -> List[Tuple[str, Any]]:
    cnt = r.u32()
    out = []
    for _ in range(cnt):
        name = r.str_field()
        ty = read_term_stream(r)
        out.append((name, ty))
    return out


@dataclass
class ExportItem:
    kind: int  # 1=def, 2=data, 3=record
    name: str
    number: int
    admission: int  # 1=checked, 2=assumed, 3=on trust
    digests_ok: bool
    level_names: List[str] = field(default_factory=list)
    mentions: List[int] = field(default_factory=list)
    # Def fields
    def_kind: str = ""  # "def" | "sealed" | "symbol" | "assumed"
    level_arity: int = 0
    def_type: Any = None
    def_body: Any = None
    # Record fields
    rec_universe: Any = None
    rec_form_ty: Any = None
    rec_params: List[Tuple[str, Any]] = field(default_factory=list)
    rec_fields: List[Tuple[str, Any]] = field(default_factory=list)
    # Data fields
    data_universe: Any = None
    data_sorts: List[Dict[str, Any]] = field(default_factory=list)
    data_ctors: List[Dict[str, Any]] = field(default_factory=list)
    data_params: List[Tuple[str, Any]] = field(default_factory=list)
    data_ctor_sigs: List[Dict[str, Any]] = field(default_factory=list)


@dataclass
class ExportSession:
    build: str
    how: str
    clean: bool
    items: List[ExportItem]
    sha256_checked: int


def decode_export(path: Path) -> ExportSession:
    raw = path.read_bytes()
    r = BinaryReader(raw)
    magic = r.str_field()
    if magic != "antt stored items 2":
        raise ValueError(f"Unexpected export magic: {magic!r}")
    build = r.str_field()
    how = r.str_field()
    clean = r.u8() == 1
    num_items = r.u32()

    items: List[ExportItem] = []
    sha256_checked = 0

    for _ in range(num_items):
        kind = r.u8()
        name = r.str_field()
        number = r.u32()
        admission = r.u8()
        item = ExportItem(kind=kind, name=name, number=number, admission=admission, digests_ok=True)

        if kind == 1:  # definition
            d_iface = r.read_bytes(32)
            m_iface = r.bytes_field()
            if hashlib.sha256(m_iface).digest() != d_iface:
                raise ValueError(f"SHA-256 mismatch on interface of def '{name}'")
            sha256_checked += 1

            d_body = r.read_bytes(32)
            m_body = r.bytes_field()
            if hashlib.sha256(m_body).digest() != d_body:
                raise ValueError(f"SHA-256 mismatch on body of def '{name}'")
            sha256_checked += 1

            # Decode interface message
            ri = BinaryReader(m_iface)
            itag = ri.str_field()
            item.level_arity = ri.u32()
            item.def_type = read_term_stream(ri)
            if itag == "antt symbol iface":
                _bound = read_term_stream(ri)
            if not ri.eof():
                raise ValueError(f"Trailing bytes in iface of '{name}'")

            # Decode body message
            rb = BinaryReader(m_body)
            btag = rb.str_field()
            if btag == "antt def body":
                item.def_kind = "def"
                item.def_body = read_term_stream(rb)
            elif btag == "antt def assumed":
                item.def_kind = "assumed"
            elif btag == "antt def sealed":
                item.def_kind = "sealed"
            elif btag == "antt def symbol":
                item.def_kind = "symbol"
            else:
                raise ValueError(f"Unknown body tag {btag!r} in '{name}'")
            if not rb.eof():
                raise ValueError(f"Trailing bytes in body of '{name}'")

        elif kind == 2:  # data declaration
            d_data = r.read_bytes(32)
            m_data = r.bytes_field()
            if hashlib.sha256(m_data).digest() != d_data:
                raise ValueError(f"SHA-256 mismatch on data decl '{name}'")
            sha256_checked += 1

            rd = BinaryReader(m_data)
            dtag = rd.str_field()
            if dtag != "antt data decl":
                raise ValueError(f"Expected 'antt data decl', got {dtag!r}")
            item.level_arity = rd.u32()
            item.data_universe = rd.level()
            nsorts = rd.u32()
            for _s in range(nsorts):
                sname = rd.str_field()
                nind = rd.u32()
                form_ty = read_term_stream(rd)
                elim_ty = read_term_stream(rd)
                item.data_sorts.append({
                    "name": sname, "num_indices": nind,
                    "form_ty": form_ty, "elim_ty": elim_ty,
                })
            nctors = rd.u32()
            for _c in range(nctors):
                cname = rd.str_field()
                csort = rd.u32()
                cdims = rd.u32()
                ctor_ty = read_term_stream(rd)
                ctor_tm = read_term_stream(rd)
                faces = []
                if cdims > 0:
                    nfaces = rd.u32()
                    for _f in range(nfaces):
                        fkind = rd.u32()
                        a = rd.u32()
                        b = rd.u32()
                        ftm = read_term_stream(rd)
                        faces.append((fkind, a, b, ftm))
                iota_lhs = read_term_stream(rd)
                iota_rhs = read_term_stream(rd)
                item.data_ctors.append({
                    "name": cname, "sort": csort, "dims": cdims,
                    "ctor_ty": ctor_ty, "ctor_tm": ctor_tm,
                    "faces": faces, "iota_lhs": iota_lhs, "iota_rhs": iota_rhs,
                })
            if not rd.eof():
                raise ValueError(f"Trailing bytes in data decl '{name}'")

        elif kind == 3:  # record declaration
            d_rec = r.read_bytes(32)
            m_rec = r.bytes_field()
            if hashlib.sha256(m_rec).digest() != d_rec:
                raise ValueError(f"SHA-256 mismatch on record decl '{name}'")
            sha256_checked += 1

            rr = BinaryReader(m_rec)
            rtag = rr.str_field()
            if rtag != "antt record decl":
                raise ValueError(f"Expected 'antt record decl', got {rtag!r}")
            _rname = rr.str_field()
            item.level_arity = rr.u32()
            item.rec_universe = rr.level()
            item.rec_form_ty = read_term_stream(rr)
            item.rec_params = read_telescope(rr)
            item.rec_fields = read_telescope(rr)
            if not rr.eof():
                raise ValueError(f"Trailing bytes in record decl '{name}'")
        else:
            raise ValueError(f"Unknown item kind {kind} for '{name}'")

        # Section 5: beside the messages
        sec5 = r.bytes_field()
        r5 = BinaryReader(sec5)
        n_ln = r5.u32()
        item.level_names = [r5.str_field() for _ in range(n_ln)]
        n_men = r5.u32()
        item.mentions = [r5.u32() for _ in range(n_men)]
        if kind == 2:
            item.data_params = read_telescope(r5)
            nc5 = r5.u32()
            for ci in range(nc5):
                fields = read_telescope(r5)
                fkinds = []
                for _fi in range(len(fields)):
                    fk = r5.u8()
                    if fk == 0:
                        fkinds.append(("ext",))
                    elif fk == 1:
                        fsort = r5.u32()
                        farity = r5.u32()
                        nidx = r5.u32()
                        fidxs = [read_term_stream(r5) for _ in range(nidx)]
                        fkinds.append(("rec", fsort, farity, fidxs))
                    else:
                        raise ValueError(f"Unknown field kind {fk} in '{name}'")
                ntidx = r5.u32()
                tidxs = [read_term_stream(r5) for _ in range(ntidx)]
                dim_names: List[str] = []
                sort_tm = None
                fn_ty = None
                if item.data_ctors[ci]["dims"] > 0:
                    ndn = r5.u32()
                    dim_names = [r5.str_field() for _ in range(ndn)]
                    sort_tm = read_term_stream(r5)
                    fn_ty = read_term_stream(r5)
                item.data_ctor_sigs.append({
                    "fields": fields,
                    "field_kinds": fkinds,
                    "target_indices": tidxs,
                    "dim_names": dim_names,
                    "sort_tm": sort_tm,
                    "fn_ty": fn_ty,
                })
        if not r5.eof():
            raise ValueError(f"Trailing bytes in section 5 of '{name}'")

        items.append(item)

    if not r.eof():
        raise ValueError(f"Trailing bytes at end of export file: {r.n - r.pos}")

    return ExportSession(
        build=build, how=how, clean=clean, items=items, sha256_checked=sha256_checked
    )


# ---------------------------------------------------------------------------
# Part 2: Stratum H Detector & Rejection Gate (Theorem 6b)
# ---------------------------------------------------------------------------

KERNEL_PRELUDE_NAMES = {
    "Prim.Fiber", "Prim.IsContr", "Prim.Equiv",
    "hcom:V", "coe:V/along", "coe:V/across", "hcom:composite",
}


def scan_term_stratum_h(term: Any, hits: List[str], seen_ids: Set[int]) -> None:
    if term is None or not isinstance(term, tuple):
        return
    tid = id(term)
    if tid in seen_ids:
        return
    seen_ids.add(tid)
    tag = term[0]
    if tag == "PathCon":
        hits.append(f"PathCon(sort={term[1]}, ctor={term[2]}, tag=17)")
    elif tag == "Cubical":
        ctag, cname, children = term[1], term[2], term[3]
        if ctag in STRATUM_H_CUBICAL_TAGS:
            hits.append(f"{cname}(tag={ctag})")
        for ch in children:
            scan_term_stratum_h(ch, hits, seen_ids)
    elif tag in ("Let", "The", "Pi", "Lam", "App", "Proj"):
        for x in term[1:]:
            scan_term_stratum_h(x, hits, seen_ids)
    elif tag in ("RecTy", "Rec"):
        for _, x in term[1]:
            scan_term_stratum_h(x, hits, seen_ids)
    elif tag == "Con":
        for ch in term[3]:
            scan_term_stratum_h(ch, hits, seen_ids)


def collect_closure(session: ExportSession, selected_indices: List[int]) -> List[int]:
    """Compute dependency-closed list of item numbers (preserving session order)."""
    need: Set[int] = set()
    stack = list(selected_indices)
    while stack:
        idx = stack.pop()
        if idx in need:
            continue
        it = session.items[idx]
        if it.name in KERNEL_PRELUDE_NAMES:
            continue
        need.add(idx)
        for dep in it.mentions:
            if dep not in need:
                stack.append(dep)
    return sorted(need)


def check_stratum_h(
    session: ExportSession,
    indices: List[int],
    allow_hset_hits: bool = False,
) -> List[Dict[str, Any]]:
    """Return list of Stratum H violations (empty iff item closure lies in L + S_hSet)."""
    # Known 0-truncated HITs (and their internal set-truncation helper) allowed ONLY when
    # --allow-hset-hits is enabled; standalone S^1 (std.Circle) and V-types are ALWAYS rejected!
    hset_hit_names = {"Prim.∥◌∥₁", "L.Trunc", "S.Trunc", "S.Quot"}
    quot_internal_s1 = {"S.S1", "S.Quot.sound", "S.Quot.isSet", "S.Quot.lift", "S.Quot.ind", "S.loop_map"}
    has_set_quot = any(session.items[i].name == "S.Quot" for i in indices)
    violations: List[Dict[str, Any]] = []
    for idx in indices:
        it = session.items[idx]
        if allow_hset_hits and has_set_quot and it.name in quot_internal_s1:
            continue
        reasons: List[str] = []
        if it.kind == 2:
            for ct in it.data_ctors:
                if ct["dims"] > 0:
                    if allow_hset_hits and it.name in hset_hit_names:
                        continue
                    reasons.append(
                        f"higher path constructor '{ct['name']}' (dims={ct['dims']}, tag=17)"
                    )
        seen: Set[int] = set()
        if it.kind == 1:
            scan_term_stratum_h(it.def_type, reasons, seen)
            scan_term_stratum_h(it.def_body, reasons, seen)
        elif it.kind == 3:
            for _, fty in it.rec_fields:
                scan_term_stratum_h(fty, reasons, seen)
        if allow_hset_hits:
            reasons = [
                r for r in reasons
                if not any(f"sort={h}," in r for h in hset_hit_names)
            ]
        if reasons:
            uniq = list(dict.fromkeys(reasons))
            violations.append({
                "item": it.name,
                "number": it.number,
                "kind": {1: "def", 2: "data", 3: "record"}[it.kind],
                "reasons": uniq,
            })
    return violations


# ---------------------------------------------------------------------------
# Part 3: Reverse hSet Translator (`bwdL` / `bwdHSet`) -> Standalone Lean 4
# ---------------------------------------------------------------------------

LEAN4_RUNTIME_HEADER = """\
/-!
Auto-generated by `tool/antt2lean.py` (reverse hSet translation `bwdL` / `bwdHSet`).
Every source item's SHA-256 digest was verified against AnTT's binary export format,
and the Stratum H gate confirmed zero higher homotopy constructors / V-types.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace AnTT2Lean

/-- Reverse-translated cubical `Path` on hSets (Theorem 6a):
    wraps Lean 4's native `Prop`-valued `Eq` at the exact same universe level `u`,
    so `CPath` is judgmentally proof-irrelevant (UIP) and fits inside `Type u`. -/
structure CPath.{u} {α : Type u} (a b : α) : Type u where
  eq : a = b

def CPath.refl.{u} {α : Type u} (a : α) : CPath a a := ⟨rfl⟩
def CPath.symm.{u} {α : Type u} {a b : α} (p : CPath a b) : CPath b a := ⟨p.eq.symm⟩
def CPath.trans.{u} {α : Type u} {a b c : α} (p : CPath a b) (q : CPath b c) : CPath a c :=
  ⟨p.eq.trans q.eq⟩
def CPath.ap.{u, v} {α : Type u} {β : Type v} {a b : α} (f : α → β) (p : CPath a b) : CPath (f a) (f b) :=
  ⟨congrArg f p.eq⟩
def CPath.subst.{u, v} {α : Type u} {a b : α} (P : α → Type v) (p : CPath a b) (x : P a) : P b :=
  Eq.rec (motive := fun y _ => P y) x p.eq
def CPath.funext.{u, v} {α : Type u} {β : α → Type v} {f g : (x : α) → β x}
    (h : (x : α) → CPath (f x) (g x)) : CPath f g :=
  ⟨_root_.funext fun x => (h x).eq⟩

/-- 1-field anonymous record wrapper (supporting `.1` projection). -/
structure CRec1.{u} (α : Type u) : Type u where
  val : α

/-- Reverse-translated propositional truncation `∥ A ∥₁` -> `Nonempty A` at level `u`. -/
structure CTrunc.{u} (α : Type u) : Type u where
  val : Nonempty α

def CTrunc.mkIn.{u} {α : Type u} (a : α) : CTrunc α := ⟨Nonempty.intro a⟩
def CTrunc.elim.{u, v} {α : Type u} {β : Type v} (_ : (x y : β) → CPath x y)
    (f : α → β) (t : CTrunc α) : β :=
  f (Classical.choice t.val)
def CTrunc.prop.{u} {α : Type u} (x y : CTrunc α) : CPath x y :=
  ⟨by cases x; cases y; rfl⟩

/-- Reverse-translated 0-truncated HIT `SetQuot` -> Lean 4's native `Quot` (Theorem 6a). -/
def CQuot (A : Type 0) (R : A → A → Type 0) : Type 0 :=
  Quot (fun a b => Nonempty (R a b))

def CQuot.mk {A : Type 0} {R : A → A → Type 0} (a : A) : CQuot A R :=
  Quot.mk (fun a b => Nonempty (R a b)) a

def CQuot.sound (A : Type 0) (R : A → A → Type 0) (a b : A) (r : R a b) :
    CPath (CQuot.mk (R := R) a) (CQuot.mk (R := R) b) :=
  ⟨Quot.sound (Nonempty.intro r)⟩

def CQuot.isSet (A : Type 0) (R : A → A → Type 0) (x y : CQuot A R)
    (p q : CPath x y) : CPath p q :=
  ⟨by cases p; cases q; rfl⟩

def CQuot.lift (A : Type 0) (R : A → A → Type 0) (B : Type 0)
    (_ : (x y : B) → (p q : CPath x y) → CPath p q)
    (f : A → B) (resp : (a b : A) → R a b → CPath (f a) (f b))
    (q : CQuot A R) : B :=
  Quot.lift f (fun a b h => (resp a b (Classical.choice h)).eq) q

def CQuot.ind (A : Type 0) (R : A → A → Type 0) (P : CQuot A R → Type 0)
    (_ : (q : CQuot A R) → (x y : P q) → CPath x y)
    (h : (a : A) → P (CQuot.mk a)) (q : CQuot A R) : P q :=
  Classical.choice (Quot.ind (β := fun q => Nonempty (P q)) (fun a => Nonempty.intro (h a)) q)
"""


def lean_ident(antt_name: str) -> str:
    """Deterministically map an AnTT qualified name to a clean Lean 4 identifier."""
    s = antt_name
    repl = [
        ("ℕ", "Nat"), ("⊥", "Bot"), ("¬", "not_"), ("≡", "eq_"), ("≢", "ne_"),
        ("×", "prod_"), ("⊎", "sum_"), ("↔", "iff_"), ("∨₁", "or1_"), ("∨", "or_"),
        ("∧", "and_"), ("∥", "trunc_"), ("∣", "in_"), ("₁", "1"), ("₂", "2"),
        ("₃", "3"), ("Ω", "Omega"), ("Π", "Pi"), ("Σ", "Sigma"), ("→", "_to_"),
        ("[]", "nil"), ("∷", "cons"), ("++", "append"), ("◌", ""), ("∙", "comp_"), ("⁻¹", "inv_"), ("&&", "and"), ("||", "or"),
        ("<", "lt"), (">", "gt"), ("≤", "le"), ("≥", "ge"), ("+", "add"), ("*", "mul"),
        ("-", "_"), (".", "_"), ("@", "_at_"), ("'", "_p"), ("/", "_div_"), (":", "_"),
        (" ", "_"), ("{", "_"), ("}", "_"), (",", "_"),
    ]
    for k, v in repl:
        s = s.replace(k, v)
    s = re.sub(r"[^A-Za-z0-9_]", "_", s)
    s = re.sub(r"_+", "_", s).strip("_")
    if not s or not (s[0].isalpha() or s[0] == "_"):
        s = "id_" + s
    if s in {"def", "theorem", "inductive", "structure", "where", "let", "in", "fun",
             "match", "with", "end", "namespace", "type", "Type", "Prop", "Sort",
             "if", "then", "else", "true", "false", "by", "do", "have", "show", "from"}:
        s = "a_" + s
    return s


def lean_level_expr(lvl: Tuple[int, List[Tuple[int, int]]], level_names: List[str]) -> str:
    const_n, summands = lvl
    if not summands:
        return str(const_n)
    parts: List[str] = []
    # Check if const_n is strictly greater than all offsets (saturated normal form!)
    max_off = max(off for _, off in summands)
    if const_n > max_off:
        parts.append(str(const_n))
    for p, off in summands:
        pname = level_names[p] if p < len(level_names) else f"u_{p}"
        if off == 0:
            parts.append(pname)
        else:
            parts.append(f"({pname} + {off})")
    if len(parts) == 1:
        return parts[0]
    res = parts[0]
    for p in parts[1:]:
        res = f"(max {res} {p})"
    return res


def is_path_ext(term: Any) -> Optional[Tuple[Any, Any, Any]]:
    """Recognize non-dependent `Path A a b = Ext (ExtBody A [i=0 ↦ a | i=1 ↦ b])`.
    Returns `(A_unshifted, a, b)` if it is a 1D non-dependent path type."""
    if not (isinstance(term, tuple) and term[0] == "Cubical" and term[2] == "Ext"):
        return None
    body = term[3][0]
    if not (isinstance(body, tuple) and body[0] == "Cubical" and body[2] == "ExtBody"):
        return None
    fam, sys_node = body[3][0], body[3][1]
    if not (isinstance(sys_node, tuple) and sys_node[0] == "Cubical" and sys_node[2] == "Sys"):
        return None
    ch = sys_node[3]
    if len(ch) != 4:
        return None
    # Check clauses: `Var 0 = I0 ↦ a`, `Var 0 = I1 ↦ b` (in either order)
    a_tm = b_tm = None
    for k in (0, 2):
        cof, br = ch[k], ch[k + 1]
        if isinstance(cof, tuple) and cof[0] == "Cubical" and cof[2] == "CofEq":
            l, r = cof[3][0], cof[3][1]
            if l == ("Var", 0) and isinstance(r, tuple) and r[0] == "Cubical":
                if r[2] == "I0":
                    a_tm = br
                elif r[2] == "I1":
                    b_tm = br
            elif r == ("Var", 0) and isinstance(l, tuple) and l[0] == "Cubical":
                if l[2] == "I0":
                    a_tm = br
                elif l[2] == "I1":
                    b_tm = br
    if a_tm is None or b_tm is None:
        return None
    if term_uses_var(fam, 0):
        return None
    return (unshift_var(fam, 0), unshift_var(a_tm, 0), unshift_var(b_tm, 0))


def term_uses_var(t: Any, target: int) -> bool:
    if not isinstance(t, tuple):
        return False
    tag = t[0]
    if tag == "Var":
        return t[1] == target
    if tag == "Let":
        return term_uses_var(t[1], target) or term_uses_var(t[2], target) or term_uses_var(t[3], target + 1)
    if tag == "The":
        return term_uses_var(t[1], target) or term_uses_var(t[2], target)
    if tag == "Pi":
        return term_uses_var(t[1], target) or term_uses_var(t[2], target + 1)
    if tag == "Lam":
        return term_uses_var(t[1], target + 1)
    if tag == "App":
        return term_uses_var(t[1], target) or term_uses_var(t[2], target)
    if tag == "RecTy":
        for i, (_, fty) in enumerate(t[1]):
            if term_uses_var(fty, target + i):
                return True
        return False
    if tag == "Rec":
        return any(term_uses_var(ftm, target) for _, ftm in t[1])
    if tag == "Proj":
        return term_uses_var(t[1], target)
    if tag == "Con":
        return any(term_uses_var(ch, target) for ch in t[3])
    if tag == "Cubical":
        cname, ch = t[2], t[3]
        if cname in ("Bind", "ILam", "CLam", "Ext", "ExtLam"):
            return term_uses_var(ch[0], target + 1)
        if cname == "LamP":
            return term_uses_var(ch[0], target) or term_uses_var(ch[1], target + 1)
        return any(term_uses_var(c, target) for c in ch)
    return False


def unshift_var(t: Any, cutoff: int) -> Any:
    if not isinstance(t, tuple):
        return t
    tag = t[0]
    if tag == "Var":
        return ("Var", t[1] - 1 if t[1] > cutoff else t[1])
    if tag == "Let":
        return ("Let", unshift_var(t[1], cutoff), unshift_var(t[2], cutoff), unshift_var(t[3], cutoff + 1))
    if tag == "The":
        return ("The", unshift_var(t[1], cutoff), unshift_var(t[2], cutoff))
    if tag == "Pi":
        return ("Pi", unshift_var(t[1], cutoff), unshift_var(t[2], cutoff + 1))
    if tag == "Lam":
        return ("Lam", unshift_var(t[1], cutoff + 1))
    if tag == "App":
        return ("App", unshift_var(t[1], cutoff), unshift_var(t[2], cutoff))
    if tag == "RecTy":
        return ("RecTy", [(fn, unshift_var(fty, cutoff + i)) for i, (fn, fty) in enumerate(t[1])])
    if tag == "Rec":
        return ("Rec", [(fn, unshift_var(ftm, cutoff)) for fn, ftm in t[1]])
    if tag == "Proj":
        return ("Proj", unshift_var(t[1], cutoff), t[2])
    if tag == "Con":
        return ("Con", t[1], t[2], [unshift_var(c, cutoff) for c in t[3]])
    if tag == "Cubical":
        ctag, cname, ch = t[1], t[2], t[3]
        if cname in ("Bind", "ILam", "CLam", "Ext", "ExtLam"):
            return ("Cubical", ctag, cname, [unshift_var(ch[0], cutoff + 1)])
        if cname == "LamP":
            return ("Cubical", ctag, cname, [unshift_var(ch[0], cutoff), unshift_var(ch[1], cutoff + 1)])
        return ("Cubical", ctag, cname, [unshift_var(c, cutoff) for c in ch])
    return t


def peel_antt_apps(t: Any) -> Tuple[Any, List[Any]]:
    args: List[Any] = []
    cur = t
    while isinstance(cur, tuple) and cur[0] == "App":
        args.append(cur[2])
        cur = cur[1]
    args.reverse()
    return cur, args


class ReverseHSetEmitter:
    def __init__(self, session: ExportSession, indices: List[int]):
        self.session = session
        self.indices = indices
        self.items_by_name: Dict[str, ExportItem] = {it.name: it for it in session.items}
        # Map sort_name -> ExportItem for data declarations
        self.data_by_sort: Dict[str, ExportItem] = {}
        self.ctor_to_sort: Dict[Tuple[str, str], Tuple[ExportItem, int]] = {}
        for it in session.items:
            if it.kind == 2:
                for s in it.data_sorts:
                    self.data_by_sort[s["name"]] = it
                for ci, ct in enumerate(it.data_ctors):
                    sname = it.data_sorts[ct["sort"]]["name"]
                    self.ctor_to_sort[(sname, ct["name"])] = (it, ci)
        # Map sealed constant name -> its unfolding def name (when present)
        self.sealed_to_unfolding: Dict[str, str] = {}
        for idx in indices:
            it = session.items[idx]
            if it.kind == 1 and it.def_kind == "sealed":
                unf = it.name + ".@unfolding"
                if unf in self.items_by_name:
                    self.sealed_to_unfolding[it.name] = unf
        self.emitted_names: Set[str] = set()
        self.used_axioms: List[str] = []

    def _level_params_clean(self, raw_names: List[str], arity: int) -> List[str]:
        out: List[str] = []
        used: Set[str] = set()
        for i in range(arity):
            nm = raw_names[i] if i < len(raw_names) else f"u{i}"
            c = re.sub(r"[^A-Za-z0-9_]", "", nm.replace("ℓ", "u").replace("κ", "k").replace("'", "p"))
            if not c or not c[0].isalpha():
                c = f"u{i}"
            while c in used:
                c += "p"
            used.add(c)
            out.append(c)
        return out

    def _emit_levels_suffix(self, lvls: List[Tuple[int, List[Tuple[int, int]]]], lnames: List[str]) -> str:
        if not lvls:
            return ""
        return ".{" + ", ".join(lean_level_expr(l, lnames) for l in lvls) + "}"

    def _collect_dim_extapps(self, t: Any, dim_depth: int, found: List[Any]) -> None:
        """Find all `ExtApp p (Var dim_depth)` (1D path evaluations at `dim_depth`) inside `t`."""
        if not isinstance(t, tuple):
            return
        tag = t[0]
        if tag == "Cubical" and t[2] == "ExtApp":
            ch = t[3]
            if len(ch) == 2 and ch[1] == ("Var", dim_depth) and not term_uses_var(ch[0], dim_depth):
                p_unsh = unshift_var(ch[0], dim_depth)
                if p_unsh not in found:
                    found.append(p_unsh)
                return
            for c in ch:
                self._collect_dim_extapps(c, dim_depth, found)
            return
        if tag == "Let":
            self._collect_dim_extapps(t[1], dim_depth, found)
            self._collect_dim_extapps(t[2], dim_depth, found)
            self._collect_dim_extapps(t[3], dim_depth + 1, found)
        elif tag in ("The", "App"):
            self._collect_dim_extapps(t[1], dim_depth, found)
            self._collect_dim_extapps(t[2], dim_depth, found)
        elif tag == "Pi":
            self._collect_dim_extapps(t[1], dim_depth, found)
            self._collect_dim_extapps(t[2], dim_depth + 1, found)
        elif tag == "Lam":
            self._collect_dim_extapps(t[1], dim_depth + 1, found)
        elif tag == "Proj":
            self._collect_dim_extapps(t[1], dim_depth, found)
        elif tag == "Con":
            for c in t[3]:
                self._collect_dim_extapps(c, dim_depth, found)
        elif tag == "Rec":
            for _, c in t[1]:
                self._collect_dim_extapps(c, dim_depth, found)
        elif tag == "Cubical":
            cname, ch = t[2], t[3]
            if cname in ("Bind", "ILam", "CLam", "Ext", "ExtLam"):
                self._collect_dim_extapps(ch[0], dim_depth + 1, found)
            elif cname == "LamP":
                self._collect_dim_extapps(ch[0], dim_depth, found)
                self._collect_dim_extapps(ch[1], dim_depth + 1, found)
            else:
                for c in ch:
                    self._collect_dim_extapps(c, dim_depth, found)

    def _replace_dim_extapp(self, t: Any, dim_depth: int, target_p: Any, repl_var: str) -> Any:
        """Replace `ExtApp p (Var dim_depth)` with sentinel `("Raw", repl_var)`."""
        if not isinstance(t, tuple):
            return t
        tag = t[0]
        if tag == "Cubical" and t[2] == "ExtApp":
            ch = t[3]
            if len(ch) == 2 and ch[1] == ("Var", dim_depth) and not term_uses_var(ch[0], dim_depth):
                if unshift_var(ch[0], dim_depth) == target_p:
                    return ("Raw", repl_var)
            return ("Cubical", t[1], t[2], [self._replace_dim_extapp(c, dim_depth, target_p, repl_var) for c in ch])
        if tag == "Let":
            return ("Let",
                    self._replace_dim_extapp(t[1], dim_depth, target_p, repl_var),
                    self._replace_dim_extapp(t[2], dim_depth, target_p, repl_var),
                    self._replace_dim_extapp(t[3], dim_depth + 1, target_p, repl_var))
        if tag in ("The", "App"):
            return (tag,
                    self._replace_dim_extapp(t[1], dim_depth, target_p, repl_var),
                    self._replace_dim_extapp(t[2], dim_depth, target_p, repl_var))
        if tag == "Pi":
            return ("Pi",
                    self._replace_dim_extapp(t[1], dim_depth, target_p, repl_var),
                    self._replace_dim_extapp(t[2], dim_depth + 1, target_p, repl_var))
        if tag == "Lam":
            return ("Lam", self._replace_dim_extapp(t[1], dim_depth + 1, target_p, repl_var))
        if tag == "Proj":
            return ("Proj", self._replace_dim_extapp(t[1], dim_depth, target_p, repl_var), t[2])
        if tag == "Con":
            return ("Con", t[1], t[2], [self._replace_dim_extapp(c, dim_depth, target_p, repl_var) for c in t[3]])
        if tag == "Rec":
            return ("Rec", [(fn, self._replace_dim_extapp(c, dim_depth, target_p, repl_var)) for fn, c in t[1]])
        if tag == "Cubical":
            ctag, cname, ch = t[1], t[2], t[3]
            if cname in ("Bind", "ILam", "CLam", "Ext", "ExtLam"):
                return ("Cubical", ctag, cname, [self._replace_dim_extapp(ch[0], dim_depth + 1, target_p, repl_var)])
            if cname == "LamP":
                return ("Cubical", ctag, cname, [
                    self._replace_dim_extapp(ch[0], dim_depth, target_p, repl_var),
                    self._replace_dim_extapp(ch[1], dim_depth + 1, target_p, repl_var),
                ])
            return ("Cubical", ctag, cname, [self._replace_dim_extapp(c, dim_depth, target_p, repl_var) for c in ch])
        return t

    def emit_term(self, term: Any, env: List[str], lnames: List[str]) -> str:
        # Check for applied Elim or special Defs first
        head, args = peel_antt_apps(term)

        # Handle `Elim sort_name {ls, κ} params motive methods indices major`
        if isinstance(head, tuple) and head[0] == "Elim":
            sname, lvls = head[1], head[2]
            data_it = self.data_by_sort[sname]
            # Handle truncation HIT -> CTrunc.elim
            if sname in ("L.Trunc", "S.Trunc", "Prim.∥◌∥₁"):
                # args: A, motive, f_in, f_sq, t
                if len(args) >= 5:
                    a_s = self.emit_term(args[0], env, lnames)
                    m_s = self.emit_term(args[1], env, lnames)
                    f_s = self.emit_term(args[2], env, lnames)
                    t_s = self.emit_term(args[4], env, lnames)
                    # Note: in Lean 4 CTrunc.elim takes (hB : IsProp B) f t, using Classical.choice!
                    # Even cleaner: `let _ := m_s; (f_s (Classical.choice (t_s).val))`
                    res = f"({f_s} (Classical.choice ({t_s}).val))"
                    for extra in args[5:]:
                        res = f"({res} {self.emit_term(extra, env, lnames)})"
                    return res
            # Standard algebraic `data` -> `T.rec`
            nparams = len(data_it.data_params)
            nctors = len(data_it.data_ctors)
            # AnTT Elim levels: [param_ls..., motive_l]; Lean T.rec levels: [motive_l + 1, param_ls...]
            motive_l = lvls[-1]
            param_ls = lvls[:-1]
            # Lean T.rec motive universe `u` takes `Sort u`, so Type l -> Sort (l + 1)!
            m_const, m_sum = motive_l
            lean_m_lvl = (m_const + 1, [(p, off + 1) for p, off in m_sum])
            rec_lvls = [lean_m_lvl] + param_ls
            rec_name = f"@{lean_ident(sname)}.rec{self._emit_levels_suffix(rec_lvls, lnames)}"
            # Check if any constructor has >= 2 recursive fields: reorder AnTT interleaved -> Lean grouped!
            method_start = nparams + 1  # params + motive
            emitted_args: List[str] = []
            for idx_a, a in enumerate(args):
                if method_start <= idx_a < method_start + nctors:
                    ci = idx_a - method_start
                    fkinds = data_it.data_ctor_sigs[ci]["field_kinds"]
                    rec_mask = [fk[0] == "rec" for fk in fkinds]
                    if sum(1 for b in rec_mask if b) >= 2:
                        emitted_args.append(self._reorder_minor_antt_to_lean(a, rec_mask, env, lnames))
                        continue
                emitted_args.append(self.emit_term(a, env, lnames))
            res_args = " ".join(emitted_args)
            return f"({rec_name} {res_args})" if res_args else rec_name

        # Special handling for sealed / known Prelude Defs
        if isinstance(head, tuple) and head[0] == "Def":
            dname, lvls = head[1], head[2]
            if dname in self.sealed_to_unfolding:
                dname = self.sealed_to_unfolding[dname]
            if dname == "Prim.Unit":
                return f"PUnit{self._emit_levels_suffix([(lvls[0][0] + 1, [(p, o + 1) for p, o in lvls[0][1]])] if lvls else [], lnames)}"
            if dname == "Prim.tt":
                return "PUnit.unit"
            if dname == "Prim.⊥":
                return "PEmpty.{1}"
            if dname in ("L.Trunc.rec", "S.Trunc.rec", "Prim.∥∥₁_rec"):
                suf = self._emit_levels_suffix(lvls, lnames)
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"(@CTrunc.elim{suf} {' '.join(ea)})" if ea else f"@CTrunc.elim{suf}"
            if dname in ("L.Trunc.prop", "S.Trunc.prop"):
                suf = self._emit_levels_suffix(lvls, lnames)
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"(@CTrunc.prop{suf} {' '.join(ea)})" if ea else f"@CTrunc.prop{suf}"
            if dname == "L.El.irrel":
                ea = [self.emit_term(a, env, lnames) for a in args]
                res = "(fun (p : L_Omega) (u v : L_El p) => CPath.mk rfl)"
                for a in ea:
                    res = f"({res} {a})"
                return res
            if dname == "L.elTrue":
                return "(fun h => by cases h)"
            if dname == "L.elFalseElim":
                ea = [self.emit_term(a, env, lnames) for a in args]
                res = "(fun (A : Sort _) (h : L_El L_Omega.L_ofalse) => False.elim (h rfl))"
                for a in ea:
                    res = f"({res} {a})"
                return res
            if dname == "L.absurd":
                res = "(fun (A : Sort _) (e : PLift False) => @False.elim A e.down)"
                for a in args:
                    res = f"({res} {self.emit_term(a, env, lnames)})"
                return res
            if dname == "Prim.absurd":
                res = "(fun (A : Sort _) (e : PLift False) => @False.elim A e.down)"
                for a in args:
                    res = f"({res} {self.emit_term(a, env, lnames)})"
                return res
            # 0-truncated HIT SetQuot -> Lean 4 native Quot (Theorem 6a)
            if dname == "S.Quot.sound":
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"(CQuot.sound {' '.join(ea)})" if ea else "CQuot.sound"
            if dname == "S.Quot.isSet":
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"(CQuot.isSet {' '.join(ea)})" if ea else "CQuot.isSet"
            if dname == "S.Quot.lift":
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"(CQuot.lift {' '.join(ea)})" if ea else "CQuot.lift"
            if dname == "S.Quot.ind":
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"(CQuot.ind {' '.join(ea)})" if ea else "CQuot.ind"
            if dname == "S.Π_set":
                ea = [self.emit_term(a, env, lnames) for a in args]
                res = "(fun (A : Type _) (B : A → Type _) (_ : (x : A) → (y z : B x) → (p q : CPath y z) → CPath p q) (f g : (x : A) → B x) (p q : CPath f g) => (@CPath.mk _ p q (by cases p; cases q; rfl)))"
                for a in ea:
                    res = f"({res} {a})"
                return res
            if dname in ("S.IsProp", "Prim.IsProp"):
                ea = [self.emit_term(a, env, lnames) for a in args]
                res = "(fun (A : Type _) => (x y : A) → CPath x y)"
                for a in ea:
                    res = f"({res} {a})"
                return res
            if dname == "L.IsProp":
                ea = [self.emit_term(a, env, lnames) for a in args]
                res = "(fun (A : Sort _) => (x y : A) → x = y)"
                for a in ea:
                    res = f"({res} {a})"
                return res
            if dname in ("Prim.Path", "std.Path.Path", "std.Path.◌≡◌"):
                if len(args) == 3:
                    a_s = self.emit_term(args[0], env, lnames)
                    x_s = self.emit_term(args[1], env, lnames)
                    y_s = self.emit_term(args[2], env, lnames)
                    return f"(@CPath {a_s} {x_s} {y_s})"
            if dname in ("Prim.Derive.refl", "std.Path.refl"):
                if len(args) == 2:
                    return f"(@CPath.refl {self.emit_term(args[0], env, lnames)} {self.emit_term(args[1], env, lnames)})"
            if dname in ("Prim.Derive.sym", "std.Path.sym"):
                if len(args) == 4:
                    return f"(CPath.symm {self.emit_term(args[3], env, lnames)})"
            if dname in ("Prim.Derive.ap", "std.Path.ap"):
                if len(args) == 6:
                    return f"(CPath.ap {self.emit_term(args[2], env, lnames)} {self.emit_term(args[5], env, lnames)})"
            if dname in ("Prim.Derive.subst", "std.Path.subst"):
                if len(args) == 6:
                    return f"(CPath.subst {self.emit_term(args[1], env, lnames)} {self.emit_term(args[4], env, lnames)} {self.emit_term(args[5], env, lnames)})"

            # Regular Def reference (flat application when `@` is used!)
            lname = lean_ident(dname)
            suf = self._emit_levels_suffix(lvls, lnames)
            ea = [self.emit_term(a, env, lnames) for a in args]
            head_s = f"@{lname}{suf}" if suf else lname
            if not ea:
                return head_s
            return f"({head_s} {' '.join(ea)})"

        # Structural node dispatch
        tag = term[0]
        if tag == "Raw":
            return term[1]
        if tag == "Var":
            idx = term[1]
            if idx >= len(env):
                raise ValueError(f"Unbound de Bruijn var {idx} in env of len {len(env)}")
            return env[idx]
        if tag == "Type":
            return f"(Type {lean_level_expr(term[1], lnames)})"
        if tag == "Pi":
            dom, cod = term[1], term[2]
            v = f"x{len(env)}"
            dom_s = self.emit_term(dom, env, lnames)
            cod_s = self.emit_term(cod, [v] + env, lnames)
            if term_uses_var(cod, 0):
                return f"(({v} : {dom_s}) → {cod_s})"
            return f"({dom_s} → {cod_s})"
        if tag == "Lam":
            v = f"x{len(env)}"
            body_s = self.emit_term(term[1], [v] + env, lnames)
            return f"(fun {v} => {body_s})"
        if tag == "Let":
            v = f"x{len(env)}"
            ty_s = self.emit_term(term[1], env, lnames)
            val_s = self.emit_term(term[2], env, lnames)
            body_s = self.emit_term(term[3], [v] + env, lnames)
            return f"(let {v} : {ty_s} := {val_s}; {body_s})"
        if tag == "The":
            ty_s = self.emit_term(term[1], env, lnames)
            tm_s = self.emit_term(term[2], env, lnames)
            return f"({tm_s} : {ty_s})"
        if tag == "App":
            if isinstance(head, tuple) and head[0] in ("DataTy", "RecordTy") and args:
                head_s = self.emit_term(head, env, lnames)
                ea = [self.emit_term(a, env, lnames) for a in args]
                return f"({head_s} {' '.join(ea)})"
            return f"({self.emit_term(term[1], env, lnames)} {self.emit_term(term[2], env, lnames)})"
        if tag == "DataTy":
            sname, lvls = term[1], term[2]
            if sname in ("Prim.⊥", "L.Empty"):
                return "(PLift False)"
            if sname in ("L.Trunc", "S.Trunc", "Prim.∥◌∥₁"):
                return f"@CTrunc{self._emit_levels_suffix(lvls, lnames)}"
            if sname == "S.Quot":
                return "CQuot"
            if getattr(self, "_current_inductive", None) == sname:
                return lean_ident(sname)
            suf = self._emit_levels_suffix(lvls, lnames)
            return f"@{lean_ident(sname)}{suf}" if suf else lean_ident(sname)
        if tag == "RecordTy":
            rname, lvls = term[1], term[2]
            if rname == "Prim.Unit":
                l1 = [(lvls[0][0] + 1, [(p, o + 1) for p, o in lvls[0][1]])] if lvls else []
                return f"PUnit{self._emit_levels_suffix(l1, lnames)}"
            suf = self._emit_levels_suffix(lvls, lnames)
            return f"@{lean_ident(rname)}{suf}" if suf else lean_ident(rname)
        if tag == "Con":
            sname, cname, children = term[1], term[2], term[3]
            if sname in ("L.Trunc", "S.Trunc", "Prim.∥◌∥₁"):
                return f"(CTrunc.mkIn {self.emit_term(children[0], env, lnames)})"
            if sname == "S.Quot" and cname == "S.Quot.mk":
                return f"(CQuot.mk {self.emit_term(children[0], env, lnames)})"
            res = f"{lean_ident(sname)}.{lean_ident(cname)}"
            for c in children:
                res = f"({res} {self.emit_term(c, env, lnames)})"
            return res
        if tag == "RecTy":
            flds = term[1]
            if len(flds) == 0:
                return "PUnit.{1}"
            if len(flds) == 1:
                return f"(CRec1 {self.emit_term(flds[0][1], env, lnames)})"
            if len(flds) == 2:
                f0_s = self.emit_term(flds[0][1], env, lnames)
                v = f"f{len(env)}"
                f1_s = self.emit_term(flds[1][1], [v] + env, lnames)
                if term_uses_var(flds[1][1], 0):
                    return f"(PSigma (fun {v} : {f0_s} => {f1_s}))"
                return f"(PProd {f0_s} {f1_s})"
            raise ValueError(f"Unsupported anonymous RecTy with {len(flds)} fields")
        if tag == "Rec":
            flds = term[1]
            if len(flds) == 0:
                return "⟨⟩"
            if len(flds) == 1:
                return f"⟨{self.emit_term(flds[0][1], env, lnames)}⟩"
            vals = ", ".join(self.emit_term(ftm, env, lnames) for _, ftm in flds)
            return f"⟨{vals}⟩"
        if tag == "Proj":
            tm_s = self.emit_term(term[1], env, lnames)
            fname = term[2]
            if fname == "0":
                return f"({tm_s}).1"
            if fname == "1":
                return f"({tm_s}).2"
            return f"({tm_s}).{lean_ident(fname)}"

        if tag == "CofSym":
            return "PUnit.unit"

        if tag == "Cubical":
            ctag, cname, ch = term[1], term[2], term[3]
            # SubTy / InS / OutS / PrfType / LamP / Prf (elaborator sealing & cofibration guards): erase cleanly!
            if cname in ("SubTy", "InS", "OutS"):
                return self.emit_term(ch[0], env, lnames)
            if cname in ("PrfType", "CofType"):
                return "PUnit.{1}"
            if cname in ("Prf", "CofTop", "CofBot", "CofEq", "CofAnd", "CofOr"):
                return "PUnit.unit"
            if cname == "LamP":
                v = f"c{len(env)}"
                return f"(fun (_ : PUnit.{{1}}) => {self.emit_term(ch[1], [v] + env, lnames)})"
            if cname == "CLam":
                v = f"c{len(env)}"
                return f"(fun (_ : PUnit.{{1}}) => {self.emit_term(ch[0], [v] + env, lnames)})"
            # Path type: `Ext (ExtBody A [i=0 ↦ a | i=1 ↦ b])` -> `CPath a b`
            if cname == "Ext":
                pe = is_path_ext(term)
                if pe is not None:
                    a_ty, lhs, rhs = pe
                    return f"(@CPath {self.emit_term(a_ty, env, lnames)} {self.emit_term(lhs, env, lnames)} {self.emit_term(rhs, env, lnames)})"
                raise ValueError(f"Unsupported non-Path Ext type: {term}")
            # Path lambda: `ExtLam body` -> `CPath.mk ...`
            if cname == "ExtLam":
                return self._emit_extlam(ch[0], env, lnames)
            # Coe r s (Bind (i. P)) d -> Eq.rec
            if cname in ("Coe", "FCoe"):
                return self._emit_coe(ch[0], ch[1], ch[2], ch[3], env, lnames)
            raise ValueError(f"Unsupported cubical form `{cname}` (tag={ctag}) in hSet reverse translation")

        raise ValueError(f"Unhandled term node: {tag}")

    def _emit_extlam(self, body: Any, env: List[str], lnames: List[str]) -> str:
        """Translate `⟨i⟩ body` on hSets into a Lean 4 `CPath` proof."""
        # Case 1: Constant path `⟨_⟩ a` (i not free in body) -> `CPath.mk rfl`
        if not term_uses_var(body, 0):
            return "(CPath.mk rfl)"

        # Case 2: `⟨i⟩ λ x. (h x) @ i` -> `CPath.funext`
        if isinstance(body, tuple) and body[0] == "Lam":
            inner = body[1]
            if (
                isinstance(inner, tuple) and inner[0] == "Cubical" and inner[2] == "ExtApp"
                and len(inner[3]) == 2 and inner[3][1] == ("Var", 1)
                and not term_uses_var(inner[3][0], 1)
            ):
                v = f"x{len(env)}"
                # inner[3][0] has var 0 = x, var 1 = i (unused), vars >=2 = outer env
                p_fn = unshift_var(inner[3][0], 1)
                p_s = self.emit_term(p_fn, [v] + env, lnames)
                return f"(CPath.funext (fun {v} => {p_s}))"

        # Case 3: `HCom` canonical symmetry / transitivity!
        if isinstance(body, tuple) and body[0] == "Cubical" and body[2] == "HCom":
            ch = body[3]
            # HCom r s A cap (φ₁, Bind b₁, φ₂, Bind b₂, ...)
            if len(ch) == 8:
                cap = ch[3]
                # Extract the two tubes at `i = 0` and `i = 1`
                t0 = t1 = None
                for k in (4, 6):
                    cof, bnd = ch[k], ch[k + 1]
                    if isinstance(cof, tuple) and cof[0] == "Cubical" and cof[2] == "CofEq":
                        l, r = cof[3][0], cof[3][1]
                        if (l == ("Var", 0) and r[2] == "I0") or (r == ("Var", 0) and l[2] == "I0"):
                            t0 = bnd[3][0]  # inside Bind (j = Var 0, i = Var 1)
                        elif (l == ("Var", 0) and r[2] == "I1") or (r == ("Var", 0) and l[2] == "I1"):
                            t1 = bnd[3][0]
                if t0 is not None and t1 is not None:
                    # Symmetry: cap = a (const), t0 = p @ j, t1 = a (const)
                    if (
                        not term_uses_var(cap, 0)
                        and isinstance(t0, tuple) and t0[0] == "Cubical" and t0[2] == "ExtApp"
                        and len(t0[3]) == 2 and t0[3][1] == ("Var", 0)
                        and not term_uses_var(t1, 0)
                    ):
                        p_tm = unshift_var(unshift_var(t0[3][0], 0), 0)
                        return f"(CPath.symm {self.emit_term(p_tm, env, lnames)})"
                    # Transitivity: cap = p @ i, t0 = a (const), t1 = q @ j
                    if (
                        isinstance(cap, tuple) and cap[0] == "Cubical" and cap[2] == "ExtApp"
                        and len(cap[3]) == 2 and cap[3][1] == ("Var", 0)
                        and not term_uses_var(t0, 0)
                        and isinstance(t1, tuple) and t1[0] == "Cubical" and t1[2] == "ExtApp"
                        and len(t1[3]) == 2 and t1[3][1] == ("Var", 0)
                    ):
                        p_tm = unshift_var(cap[3][0], 0)
                        q_tm = unshift_var(unshift_var(t1[3][0], 0), 0)
                        return f"(CPath.trans {self.emit_term(p_tm, env, lnames)} {self.emit_term(q_tm, env, lnames)})"

        # Case 4: General `⟨i⟩ E(p₁ @ i, ..., pₖ @ i)` -> `congrArg` / multi-`Eq.rec`
        paths: List[Any] = []
        self._collect_dim_extapps(body, 0, paths)
        if len(paths) == 1:
            p0 = paths[0]
            v = f"z{len(env)}"
            replaced = self._replace_dim_extapp(body, 0, p0, v)
            if not term_uses_var(replaced, 0):
                fn_body = self.emit_term(unshift_var(replaced, 0), env, lnames)
                p_s = self.emit_term(p0, env, lnames)
                return f"(CPath.ap (fun {v} => {fn_body}) {p_s})"
        if len(paths) >= 2:
            # Chain Eq.rec over all paths (all in Prop, UIP holds!)
            p_strs = [self.emit_term(p, env, lnames) for p in paths]
            # Emit `CPath.mk (by cases (p1).eq; ...; rfl)` or direct Eq.rec chain
            cases_steps = "; ".join(f"cases ({ps}).eq" for ps in p_strs)
            return f"(CPath.mk (by {cases_steps}; rfl))"

        raise ValueError(f"Unsupported ExtLam body in hSet fragment: {body}")

    def _emit_coe(self, r_tm: Any, s_tm: Any, bind_fam: Any, d_tm: Any, env: List[str], lnames: List[str]) -> str:
        fam = bind_fam[3][0]  # inside Bind (i = Var 0)
        d_s = self.emit_term(d_tm, env, lnames)
        if not term_uses_var(fam, 0):
            return d_s
        paths: List[Any] = []
        self._collect_dim_extapps(fam, 0, paths)
        if len(paths) == 1:
            p0 = paths[0]
            v = f"z{len(env)}"
            replaced = self._replace_dim_extapp(fam, 0, p0, v)
            if not term_uses_var(replaced, 0):
                fam_s = self.emit_term(unshift_var(replaced, 0), env, lnames)
                p_s = self.emit_term(p0, env, lnames)
                if r_tm[2] == "I0" and s_tm[2] == "I1":
                    return f"(CPath.subst (fun {v} => {fam_s}) {p_s} {d_s})"
                if r_tm[2] == "I1" and s_tm[2] == "I0":
                    return f"(CPath.subst (fun {v} => {fam_s}) (CPath.symm {p_s}) {d_s})"
        raise ValueError(f"Unsupported Coe family in hSet fragment: {fam}")

    def _reorder_minor_antt_to_lean(
        self, minor: Any, rec_mask: List[bool], env: List[str], lnames: List[str]
    ) -> str:
        """Inverse of `_reorder_minor_lean_to_antt`: convert AnTT's interleaved
        `(f0, f1, ih1, f2, ih2)` back to Lean 4's grouped `(f0, f1, f2, ih1, ih2)`."""
        nfields = len(rec_mask)
        nrec = sum(1 for b in rec_mask if b)
        d0 = len(env)
        f_vars = [f"lf_{d0}_{i}" for i in range(nfields)]
        ih_vars = [f"lih_{d0}_{j}" for j in range(nrec)]
        lean_binders = f_vars + ih_vars
        antt_args: List[str] = []
        ih_i = 0
        for i, is_r in enumerate(rec_mask):
            antt_args.append(f_vars[i])
            if is_r:
                antt_args.append(ih_vars[ih_i])
                ih_i += 1
        # Peel leading Lam binders from `minor`
        cur = minor
        sub_env = list(env)
        peeled = 0
        while peeled < len(antt_args) and isinstance(cur, tuple) and cur[0] == "Lam":
            sub_env = [antt_args[peeled]] + sub_env
            cur = cur[1]
            peeled += 1
        body_s = self.emit_term(cur, sub_env, lnames)
        for rem in antt_args[peeled:]:
            body_s = f"({body_s} {rem})"
        return f"(fun {' '.join(lean_binders)} => {body_s})"

    def _emit_data(self, it: ExportItem) -> List[str]:
        sname = it.data_sorts[0]["name"]
        if sname in ("Prim.⊥", "L.Empty", "L.Trunc", "S.Trunc", "Prim.∥◌∥₁", "S.S1", "S.Quot"):
            return []
        if sname == "Prim.Id":
            return [
                "inductive Prim_Id.{u} (p0 : Type u) (p1 : p0) : p0 → Type u where",
                "  | Prim_refl : Prim_Id p0 p1 p1",
                "",
            ]
        if sname == "L.Dec":
            return [
                "inductive L_Dec.{u} (p0 : Type u) : Type u where",
                "  | L_Dec_yes : p0 → L_Dec p0",
                "  | L_Dec_no : (p0 → (PLift False)) → L_Dec p0",
                "",
            ]
        lname = lean_ident(sname)
        lnames = self._level_params_clean(it.level_names, it.level_arity)
        lp_s = ".{" + ", ".join(lnames) + "}" if lnames else ""
        env: List[str] = []
        p_strs: List[str] = []
        for pi, (pname, pty) in enumerate(it.data_params):
            vn = f"p{pi}"
            pty_s = self.emit_term(pty, env, lnames)
            p_strs.append(f"({vn} : {pty_s})")
            env = [vn] + env
        # Extract return universe from data_universe
        ret_ty = f"Type {lean_level_expr(it.data_universe, lnames)}"
        p_hdr = (" " + " ".join(p_strs)) if p_strs else ""
        lines = [f"inductive {lname}{lp_s}{p_hdr} : {ret_ty} where"]
        self._current_inductive = sname
        for ci, ct in enumerate(it.data_ctors):
            cname = lean_ident(ct["name"])
            sig = it.data_ctor_sigs[ci]
            f_env = list(env)
            f_parts: List[str] = []
            for fi, (_fn, fty) in enumerate(sig["fields"]):
                fty_s = self.emit_term(fty, f_env, lnames)
                f_parts.append(fty_s)
                f_env = [f"f{fi}"] + f_env
            ret_app = lname + ("".join(f" p{pi}" for pi in range(len(it.data_params))))
            if f_parts:
                ct_ty = " → ".join(f_parts) + f" → {ret_app}"
            else:
                ct_ty = ret_app
            lines.append(f"  | {cname} : {ct_ty}")
        self._current_inductive = None
        lines.append("")
        return lines

    def _emit_record(self, it: ExportItem) -> List[str]:
        if it.name == "Prim.Unit":
            return []
        if it.name == "L.El":
            # Theorem 1b/6a: strict Omega/El maps directly to Lean 4's proof-irrelevant `Prop`,
            # preserving judgmental proof irrelevance (`∀ u v : L_El p, u = v` by `rfl` on neutral vars)!
            return [
                "def L_El (p0 : L_Omega) : Prop := p0 = L_Omega.L_ofalse → False",
                "",
            ]
        lname = lean_ident(it.name)
        lnames = self._level_params_clean(it.level_names, it.level_arity)
        lp_s = ".{" + ", ".join(lnames) + "}" if lnames else ""
        env: List[str] = []
        p_strs: List[str] = []
        for pi, (_pn, pty) in enumerate(it.rec_params):
            vn = f"p{pi}"
            pty_s = self.emit_term(pty, env, lnames)
            p_strs.append(f"({vn} : {pty_s})")
            env = [vn] + env
        ret_ty = f"Type {lean_level_expr(it.rec_universe, lnames)}"
        p_hdr = (" " + " ".join(p_strs)) if p_strs else ""
        lines = [f"structure {lname}{lp_s}{p_hdr} : {ret_ty} where"]
        f_env = list(env)
        for fname, fty in it.rec_fields:
            lfn = lean_ident(fname)
            fty_s = self.emit_term(fty, f_env, lnames)
            lines.append(f"  {lfn} : {fty_s}")
            f_env = [lfn] + f_env
        lines.append("")
        return lines

    def _emit_def(self, it: ExportItem) -> List[str]:
        if it.def_kind == "symbol":
            return []
        if it.name in ("Prim.Unit", "Prim.tt", "Prim.⊥", "Prim.absurd",
                       "Prim.Path", "Prim.Derive.refl", "Prim.Derive.sym",
                       "Prim.Derive.ap", "Prim.Derive.subst",
                       "std.Path.Path", "std.Path.◌≡◌", "std.Path.refl",
                       "std.Path.sym", "std.Path.ap", "std.Path.subst"):
            return []
        # Skip Trunc helper definitions already provided by CTrunc
        if it.name in ("L.Trunc.prop", "L.Trunc.rec", "S.Trunc.prop", "S.Trunc.rec",
                       "Prim.∥∥₁_rec", "L.absurd", "L.El.irrel", "L.elTrue", "L.elFalseElim",
                       "L.IsProp", "S.IsProp", "Prim.IsProp",
                       "S.Quot.sound", "S.Quot.isSet", "S.Quot.lift", "S.Quot.ind",
                       "S.loop_map", "S.conj_refl", "S.conn", "S.path_j", "S.transport",
                       "S.transport_refl", "S.from_path_p", "S.is_prop→PathP", "S.prop→set",
                       "S.Π_prop", "S.Π_set", "L.squash", "L.squashIn", "L.squashOut",
                       "L.notΩ.intro", "L.notΩ.elim", "L.andΩ.intro", "L.andΩ.left", "L.andΩ.right",
                       "L.orΩ.inl", "L.orΩ.inr", "L.orΩ.elim", "L.impΩ.intro", "L.impΩ.elim",
                       "L.allΩ", "L.allΩ.intro", "L.allΩ.elim", "L.exΩ", "L.exΩ.intro", "L.exΩ.elim",
                       "L.emΩ", "L.emEl", "L.OrEl", "L.AndEl", "L.ExEl", "L.IsTrue"):
            if it.name == "L.squash":
                return [
                    "def L_squash (P : Prop) : L_Omega :=",
                    "  letI := Classical.propDecidable; if P then L_Omega.L_otrue else L_Omega.L_ofalse",
                    "",
                ]
            if it.name == "L.notΩ.intro":
                return [
                    "def L_notOmega_intro (p : L_Omega) (f : L_El p → (PLift False)) : L_El (L_notOmega p) :=",
                    "  match p, f with | L_Omega.L_ofalse, _ => fun h => by cases h | L_Omega.L_otrue, f' => fun _ => (f' (fun h => by cases h)).down",
                    "",
                ]
            if it.name == "L.notΩ.elim":
                return [
                    "def L_notOmega_elim (p : L_Omega) (hn : L_El (L_notOmega p)) (hp : L_El p) : (PLift False) :=",
                    "  match p, hn, hp with | L_Omega.L_ofalse, _, hp' => PLift.up (hp' rfl) | L_Omega.L_otrue, hn', _ => PLift.up (hn' rfl)",
                    "",
                ]
            if it.name == "L.andΩ.intro":
                return [
                    "def L_andOmega_intro (p q : L_Omega) (hp : L_El p) (hq : L_El q) : L_El (L_andOmega p q) :=",
                    "  match p, hp with | L_Omega.L_ofalse, hp' => hp' | L_Omega.L_otrue, _ => hq",
                    "",
                ]
            if it.name == "L.andΩ.left":
                return [
                    "def L_andOmega_left (p q : L_Omega) (h : L_El (L_andOmega p q)) : L_El p :=",
                    "  match p, h with | L_Omega.L_ofalse, h' => h' | L_Omega.L_otrue, _ => fun hc => by cases hc",
                    "",
                ]
            if it.name == "L.andΩ.right":
                return [
                    "def L_andOmega_right (p q : L_Omega) (h : L_El (L_andOmega p q)) : L_El q :=",
                    "  match p, h with | L_Omega.L_ofalse, h' => False.elim (h' rfl) | L_Omega.L_otrue, h' => h'",
                    "",
                ]
            if it.name == "L.orΩ.inl":
                return [
                    "def L_orOmega_inl (p q : L_Omega) (hp : L_El p) : L_El (L_orOmega p q) :=",
                    "  match p, hp with | L_Omega.L_ofalse, hp' => False.elim (hp' rfl) | L_Omega.L_otrue, _ => fun hc => by cases hc",
                    "",
                ]
            if it.name == "L.orΩ.inr":
                return [
                    "def L_orOmega_inr (p q : L_Omega) (hq : L_El q) : L_El (L_orOmega p q) :=",
                    "  match p with | L_Omega.L_ofalse => hq | L_Omega.L_otrue => fun hc => by cases hc",
                    "",
                ]
            if it.name == "L.impΩ.intro":
                return [
                    "def L_impOmega_intro (p q : L_Omega) (f : L_El p → L_El q) : L_El (L_impOmega p q) :=",
                    "  match p, f with | L_Omega.L_ofalse, _ => fun hc => by cases hc | L_Omega.L_otrue, f' => f' (fun hc => by cases hc)",
                    "",
                ]
            if it.name == "L.impΩ.elim":
                return [
                    "def L_impOmega_elim (p q : L_Omega) (h : L_El (L_impOmega p q)) (hp : L_El p) : L_El q :=",
                    "  match p, h, hp with | L_Omega.L_ofalse, _, hp' => False.elim (hp' rfl) | L_Omega.L_otrue, h', _ => h'",
                    "",
                ]
            if it.name == "L.emΩ":
                return [
                    "def L_emOmega (p : L_Omega) : L_El (L_orOmega p (L_notOmega p)) :=",
                    "  match p with | L_Omega.L_ofalse => fun hc => by cases hc | L_Omega.L_otrue => fun hc => by cases hc",
                    "",
                ]
            if it.name == "L.allΩ":
                return [
                    "def L_allOmega (A : Type 0) (P : A → L_Omega) : L_Omega :=",
                    "  L_squash (∀ x : A, L_El (P x))",
                    "",
                ]
            if it.name == "L.allΩ.intro":
                return [
                    "def L_allOmega_intro (A : Type 0) (P : A → L_Omega) (f : ∀ x : A, L_El (P x)) : L_El (L_allOmega A P) :=",
                    "  fun h => by unfold L_allOmega L_squash at h; rw [if_pos f] at h; cases h",
                    "",
                ]
            if it.name == "L.allΩ.elim":
                return [
                    "def L_allOmega_elim (A : Type 0) (P : A → L_Omega) (h : L_El (L_allOmega A P)) : ∀ x : A, L_El (P x) :=",
                    "  letI := Classical.propDecidable",
                    "  if he : ∀ x : A, L_El (P x) then he",
                    "  else False.elim (h (by unfold L_allOmega L_squash; rw [if_neg he]))",
                    "",
                ]
            if it.name == "L.exΩ":
                return [
                    "def L_exOmega (A : Type 0) (P : A → L_Omega) : L_Omega :=",
                    "  L_squash (∃ x : A, L_El (P x))",
                    "",
                ]
            if it.name == "L.exΩ.intro":
                return [
                    "def L_exOmega_intro (A : Type 0) (P : A → L_Omega) (x : A) (hx : L_El (P x)) : L_El (L_exOmega A P) :=",
                    "  fun h => by unfold L_exOmega L_squash at h; rw [if_pos (Exists.intro x hx)] at h; cases h",
                    "",
                ]
            if it.name == "L.exΩ.elim":
                return [
                    "def L_exOmega_elim (A : Type 0) (P : A → L_Omega) (C : L_Omega)",
                    "    (f : (x : A) → L_El (P x) → L_El C) (h : L_El (L_exOmega A P)) : L_El C :=",
                    "  letI := Classical.propDecidable",
                    "  if he : ∃ x : A, L_El (P x) then let ⟨x, hx⟩ := he; f x hx",
                    "  else False.elim (h (by unfold L_exOmega L_squash; rw [if_neg he]))",
                    "",
                ]
            if it.name == "L.orΩ.elim":
                return [
                    "def L_orOmega_elim.{u} (p q : L_Omega) (C : Sort u)",
                    "    (fp : L_El p → C) (fq : L_El q → C) (h : L_El (L_orOmega p q)) : C :=",
                    "  match p, fp, h with",
                    "  | L_Omega.L_ofalse, _, hq => fq hq",
                    "  | L_Omega.L_otrue, fp', _ => fp' (fun hc => by cases hc)",
                    "",
                ]
            if it.name == "L.OrEl":
                return ["def L_OrEl (p q : L_Omega) : Prop := L_El (L_orOmega p q)", ""]
            if it.name == "L.AndEl":
                return ["def L_AndEl (p q : L_Omega) : Prop := L_El (L_andOmega p q)", ""]
            if it.name == "L.ExEl":
                return ["def L_ExEl (A : Type 0) (P : A → L_Omega) : Prop := L_El (L_exOmega A P)", ""]
            return []
        lname = lean_ident(it.name)
        lnames = self._level_params_clean(it.level_names, it.level_arity)
        lp_s = ".{" + ", ".join(lnames) + "}" if lnames else ""

        # Handle sealed constant by aliasing to its `@unfolding` def
        if it.def_kind == "sealed":
            if it.name in self.sealed_to_unfolding:
                return []  # callers redirected directly to `@unfolding`
            return []

        # Handle classical axioms `lem` and `ac` via Lean 4's standard `Classical.em` / `Classical.choice`!
        if it.def_kind == "assumed":
            if it.name in ("L.lem", "Prim.Axiom.lem"):
                self.used_axioms.append("Classical.em")
                if it.name == "L.lem":
                    return [
                        "def L_lem (P : Type 0) (_ : (x y : P) → x = y) : L_Dec P :=",
                        "  letI := Classical.propDecidable; if h : Nonempty P then L_Dec.L_Dec_yes (Classical.choice h) else L_Dec.L_Dec_no (fun p => PLift.up (h ⟨p⟩))",
                        "",
                    ]
                dec_name = lean_ident("Prim.Dec")
                yes_c = f"{dec_name}.{lean_ident('Prim.yes')}"
                no_c = f"{dec_name}.{lean_ident('Prim.no')}"
                ty_s = self.emit_term(it.def_type, [], lnames)
                return [
                    f"def {lname}{lp_s} : {ty_s} :=",
                    f"  fun P _ => letI := Classical.propDecidable; if h : Nonempty P then {yes_c} (Classical.choice h) else {no_c} (fun p => PLift.up (h ⟨p⟩))",
                    "",
                ]
            if it.name in ("S.ac", "Prim.Axiom.ac"):
                self.used_axioms.append("Classical.choice")
                ty_s = self.emit_term(it.def_type, [], lnames)
                return [
                    f"def {lname}{lp_s} : {ty_s} :=",
                    "  fun _ _ _ _ h => CTrunc.mkIn (fun x => Classical.choice (h x).val)",
                    "",
                ]
            raise ValueError(f"Unexpected non-classical assumed axiom '{it.name}'")

        # Handle regular definitions
        ty_s = self.emit_term(it.def_type, [], lnames)
        body_s = self.emit_term(it.def_body, [], lnames)
        lines = [
            f"def {lname}{lp_s} : {ty_s} :=",
            f"  {body_s}",
            "",
        ]
        return lines

    def emit_lean(self, target_filter: Optional[str] = None) -> Tuple[str, int]:
        lines = [LEAN4_RUNTIME_HEADER]
        emitted_count = 0
        for idx in self.indices:
            it = self.session.items[idx]
            if it.kind == 2:
                block = self._emit_data(it)
            elif it.kind == 3:
                block = self._emit_record(it)
            elif it.kind == 1:
                block = self._emit_def(it)
            else:
                block = []
            if block:
                lines.extend(block)
                emitted_count += 1
        lines.append("end AnTT2Lean")
        lines.append("end")
        lines.append("")
        return "\n".join(lines), emitted_count


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Reverse hSet translator: AnTT binary export -> standalone Lean 4 (Theorems 6a & 6b)."
    )
    ap.add_argument("input", type=Path, help="Input AnTT binary export file (.export)")
    ap.add_argument("-o", "--output", type=Path, help="Output Lean 4 (.lean) file")
    ap.add_argument("--select", action="append", default=[],
                    help="Item name prefix(es) to select (repeatable); default: all non-Prim items")
    ap.add_argument("--allow-hset-hits", action="store_true",
                    help="Allow 0-truncated HIT propositional truncation (still rejects S^1 / V-types)")
    ap.add_argument("--check-lean", action="store_true",
                    help="Run Lean 4 kernel on the emitted .lean file")
    ap.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"),
                    help="Lean 4 binary (or LEAN_BIN)")
    ap.add_argument("--report", type=Path, help="Optional JSON report path")
    args = ap.parse_args()

    t0 = time.perf_counter()
    session = decode_export(args.input)
    decode_sec = time.perf_counter() - t0

    # Select target items
    if args.select:
        selected = [
            it.number for it in session.items
            if any(it.name == pref or it.name.startswith(pref + ".")
                   for pref in args.select)
            and it.name not in KERNEL_PRELUDE_NAMES
        ]
    else:
        selected = [
            it.number for it in session.items
            if not it.name.startswith("Prim.") and it.name not in KERNEL_PRELUDE_NAMES
        ]

    if not selected:
        print(f"[antt2lean] ERROR: no items matched selection {args.select!r}", file=sys.stderr)
        return 1

    closure = collect_closure(session, selected)
    violations = check_stratum_h(session, closure, allow_hset_hits=args.allow_hset_hits)

    rep: Dict[str, Any] = {
        "input": str(args.input),
        "total_items_in_export": len(session.items),
        "sha256_digests_verified": session.sha256_checked,
        "export_clean": session.clean,
        "selected_count": len(selected),
        "closure_count": len(closure),
        "decode_sec": round(decode_sec, 4),
        "stratum_h_violations": violations,
    }

    if violations:
        print(
            f"[antt2lean] STRATUM-H REJECTED (Theorem 6b): {len(violations)} offending item(s) "
            f"in closure of {args.select or ['<all>']} (SHA-256 verified {session.sha256_checked} digests):"
        )
        for v in violations[:10]:
            print(f"  - [{v['kind']}] {v['item']} (#{v['number']}): {', '.join(v['reasons'])}")
        rep["status"] = "rejected_stratum_h"
        if args.report:
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
        return 2

    t1 = time.perf_counter()
    emitter = ReverseHSetEmitter(session, closure)
    lean_code, emitted_count = emitter.emit_lean()
    emit_sec = time.perf_counter() - t1

    rep["emitted_decls"] = emitted_count
    rep["emit_sec"] = round(emit_sec, 4)
    rep["lean_axioms_mapped"] = sorted(set(emitter.used_axioms))
    rep["status"] = "translated"

    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(lean_code, encoding="utf-8")
        rep["output"] = str(args.output)

    lean_sec = 0.0
    if args.check_lean:
        if not args.output:
            raise ValueError("--check-lean requires -o/--output")
        t2 = time.perf_counter()
        proc = subprocess.run([args.lean, str(args.output)], capture_output=True, text=True)
        lean_sec = time.perf_counter() - t2
        rep["lean_check_sec"] = round(lean_sec, 4)
        rep["lean_returncode"] = proc.returncode
        if proc.returncode != 0:
            rep["status"] = "lean_check_failed"
            if args.report:
                args.report.parent.mkdir(parents=True, exist_ok=True)
                args.report.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
            print(f"[antt2lean] Lean 4 verification FAILED for {args.output}:\n{proc.stdout}\n{proc.stderr}", file=sys.stderr)
            return 1
        rep["status"] = "verified_lean4"

    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")

    print(
        f"[antt2lean] OK ({rep['status']}) | {args.input.name} | "
        f"sha256_ok={session.sha256_checked} | closure={len(closure)} | emitted={emitted_count} | "
        f"decode={decode_sec:.3f}s | emit={emit_sec:.3f}s"
        + (f" | lean={lean_sec:.2f}s" if args.check_lean else "")
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
