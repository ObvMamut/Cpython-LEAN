/-
tools/LeanTwinDump.lean: answers the cases of tests/lean_twin_check.c from the Lean twins of
c/uscale.c (lean/Uscale/Twins.lean and the files it imports), so that the C can be compared
with its twins function by function (docs/TESTING.md, "Lean versus C").

Run it through `make -C harness twins`, or from lean/ as

    lake env lean --run ../tools/LeanTwinDump.lean CASES_FILE

CASES_FILE is what `lean_twin_check --gen` writes, one case per line, "INPUT | C-ANSWER". This
reads only INPUT, and prints "INPUT | LEAN-ANSWER" in the same format, so that equal answers
make equal lines. The kinds of case and their formats are listed in tests/lean_twin_check.c.

Design: the C and the Lean run in separate processes, joined by files. The definitions are
evaluated by the Lean interpreter from their compiled form in lean/.lake/build, with Lean's
own arbitrary-precision naturals (GMP), so nothing here is a second implementation of the
twins. Linking compiled Lean into the C harness was the alternative (docs/ARCHITECTURE.md,
open questions); it would need Mathlib compiled to native code as well, since the twins import
it, for no gain at 10^5 cases.

This is a test, not a proof: it checks the translation on the cases given, nothing more.
-/
import Uscale.Twins
import Uscale.Digits
import Uscale.TrimWord
import Uscale.Parse

namespace Uscale.TwinDump

open Uscale

def hexVal (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option ℕ :=
  match s.toList with
  | '0' :: 'x' :: ds@(_ :: _) => ds.foldlM (fun acc c => (hexVal c).map (acc * 16 + ·)) 0
  | _ => none

def quote (s : String) : String := "\"" ++ s ++ "\""

def showPair (r : ℕ × ℤ) : String := s!"{r.1} {r.2}"

def showOut (o : DtoaOut) : String :=
  s!"{quote o.digits} {o.decpt} {if o.sign then 1 else 0}"

/-- The twin's answer for one INPUT, or none if it does not parse. -/
def answer (input : String) : Option String := do
  match input.splitOn " " with
  | ["K", b] =>
    let b ← parseHex b
    let r := unpack64 b
    pure s!"{r.1} {r.2}"
  | ["L", x] =>
    let x ← x.toInt?
    pure s!"{log10_pow2 x} {log2_pow10 x} {skewed x}"
  | ["P", e, p] =>
    let e ← e.toInt?
    let p ← p.toInt?
    let c := prescale e p (log2_pow10 p)
    pure s!"{c.hi} {c.lo} {c.s}"
  | ["U", x, hi, lo, s] =>
    let x ← x.toNat?
    let hi ← hi.toNat?
    let lo ← lo.toNat?
    let s ← s.toInt?
    pure s!"{uscale x ⟨hi, lo, s⟩}"
  | ["N", u, d] =>
    let u ← u.toNat?
    let d ← d.toNat?
    pure s!"{u_floor u} {u_round u} {u_ceil u} {u_nudge u 1} {u_nudge u (-1)} \
      {u_nudge u 0} {u_div u 10} {u_div u d}"
  | ["T", x, p] =>
    let x ← x.toNat?
    let p ← p.toInt?
    pure (showPair (trim_zeros_word x p))
  | ["S", b] =>
    let b ← parseHex b
    pure (showPair (short_digits b))
  | ["F", b, n] =>
    let b ← parseHex b
    let n ← n.toNat?
    pure (showPair (fixed_width b n))
  | ["J", b] =>
    let b ← parseHex b
    pure s!"{decimal_exponent b}"
  | ["R", m, q, k] =>
    let m ← m.toNat?
    let q ← q.toInt?
    let k ← k.toInt?
    pure s!"{exact_round m q k}"
  | ["Z", n, d] =>
    let n ← n.toNat?
    let d ← d.toNat?
    pure (showPair (trim_step_word n (d, 0)))
  | ["Q", d, p] =>
    let d ← d.toNat?
    let p ← p.toInt?
    pure (match parse_digits d p with
      | none => "-1 0"
      | some b => s!"0 {b}")
  | ["W", d, p] =>
    let d ← d.toNat?
    let p ← p.toInt?
    pure (match parse_trunc d p with
      | none => "-1 0"
      | some b => s!"0 {b}")
  | ["G", d] =>
    let d ← d.toNat?
    let r := digit_string d
    pure s!"{quote r.1} {r.2}"
  | ["E", b, k] =>
    let b ← parseHex b
    let k ← k.toInt?
    let r := exact_path b k
    pure s!"{quote (digitString r.1)} {r.2}"
  | ["D", b, mode, nd] =>
    let b ← parseHex b
    let mode ← mode.toNat?
    let nd ← nd.toInt?
    pure (showOut (dtoa b mode nd))
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: lake env lean --run ../tools/LeanTwinDump.lean CASES_FILE"
    return 2
  let lines ← IO.FS.lines path
  let out ← IO.getStdout
  let mut lineno := 0
  for line in lines do
    lineno := lineno + 1
    let input := (line.splitOn " | ").headD ""
    match answer input with
    | some a => out.putStrLn (input ++ " | " ++ a)
    | none =>
      IO.eprintln s!"LeanTwinDump: {path}:{lineno}: cannot parse {line}"
      return 2
  out.flush
  return 0

end Uscale.TwinDump

def main (args : List String) : IO UInt32 := Uscale.TwinDump.main args
