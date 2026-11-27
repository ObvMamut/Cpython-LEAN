/-
tools/SpecCheck.lean: evaluate the statements of lean/Uscale/Spec.lean on concrete floats, and
compare them with CPython's own `_Py_dg_dtoa` (CLAUDE.md rule 1: before proving a statement,
evaluate it on concrete floats and compare with Python).

Run it through tools/spec_check.sh, which generates the cases (tools/spec_cases.py), gets dtoa's
raw output for them (`pycheck --batch`), and then runs, from lean/,

    lake env lean --run ../tools/SpecCheck.lean DTOA_FILE [--no-controls]

DTOA_FILE has one line per case, `0xBITS MODE NDIGITS "DIGITS" DECPT SIGN`.

Spec.lean states the contract of each mode as a predicate (`Mode0Spec`, `Mode2Spec`,
`Mode3Spec`). This file computes, from Spec.lean's own definitions only, the one output that
satisfies each predicate (the reference), and compares it with dtoa's output byte for byte.

Mutation controls: a check that cannot fail proves nothing. Each control swaps exactly one piece
of the reference for a plausible wrong one, and must differ from dtoa on at least one case;
otherwise the cases do not exercise that piece of the statement, and the check fails.

This is a test, not a proof. The reference for mode 0 is an algorithm, and its agreement with
`IsShortest` rests on the argument in the comment on `mode0Try` (and on `rnd64_convex`), not on
a Lean theorem in this file.
-/
import Uscale.Spec

namespace Uscale.SpecCheck

open Uscale

/-! ## Pieces of the reference, and the variants used by the controls -/

/-- Round to the nearest integer, ties away from zero (for r ≥ 0: up). Used only by the
controls. -/
def roundHalfAway (r : ℚ) : ℤ :=
  if r - ⌊r⌋ < 1 / 2 then ⌊r⌋ else ⌊r⌋ + 1

/-- `rnd64` with the rounding of y / 2^q swapped for `rnd`. Only the controls use it: the
reference calls Spec.lean's `rnd64` itself. -/
def rnd64With (rnd : ℚ → ℤ) (y : ℚ) : Option ℚ :=
  let q := quantumExp y
  let n := rnd (y / 2 ^ q)
  if (n : ℚ) * 2 ^ q < 2 ^ 1024 then some (n * 2 ^ q) else none

/-- With ties to even, `rnd64With` is Spec.lean's `rnd64`, so the control (i) changes only the
tie rule. -/
example : rnd64With roundHalfEven = rnd64 := rfl

/-- How the reference is put together. The default is the reference; each control changes
exactly one field. -/
structure Variant where
  /-- Mode 0: reading a decimal back. -/
  readBack : ℚ → Option ℚ := rnd64
  /-- Mode 0: on a tie between the two candidates, take the even count (else the odd one). -/
  tieEven : Bool := true
  /-- Mode 0: take the closest candidate that round trips (else v correctly rounded to L
  digits, when that round trips). -/
  closest : Bool := true
  /-- Mode 2: the number of significant digits for a requested ndigits. -/
  sigDigits : ℤ → ℤ := max 1
  /-- Mode 2: rounding at a decimal place. -/
  round2 : ℚ → ℤ → ℤ := roundAt
  /-- Mode 3: the clamp of ndigits (gh-158446). -/
  clamp : ℤ → ℤ := clampNdigits
  /-- Mode 3: rounding at a decimal place. -/
  round3 : ℚ → ℤ → ℤ := roundAt
  /-- Mode 3: decpt of an empty result, from k = −ndigits (after the clamp). -/
  emptyDecpt : ℤ → ℤ := id

/-- c = d · 10^t with d % 10 ≠ 0, for c > 0. Returns (d, t). For c = 0, returns (0, 0). -/
def stripZeros (c : ℕ) : ℕ × ℕ :=
  if c ≠ 0 ∧ c % 10 = 0 then
    let r := stripZeros (c / 10)
    (r.1, r.2 + 1)
  else (c, 0)
termination_by c
decreasing_by omega

/-- The `DtoaOut` that `Encodes s (c * 10 ^ k)`, for c > 0: strip the trailing zeros of c to get
d and k', then decpt = k' + ndigits d. It is the only one, since d has no trailing zero. -/
def encode (s : Bool) (c : ℕ) (k : ℤ) : DtoaOut :=
  let r := stripZeros c
  ⟨digitString r.1, k + r.2 + ndigits r.1, s⟩

/-! ## Mode 0 -/

/-- One step of the mode 0 search, at L significant digits, for the positive double v.

With j = Int.log 10 v (so 10^j ≤ v < 10^(j+1)) and k = j + 1 − L, a = ⌊v / 10^k⌋:
- a · 10^k is the largest number with at most L significant digits that is ≤ v. The numbers
  with at most L significant digits in [10^j, 10^(j+1)] are the multiples of 10^k there, and
  those below 10^j are below 10^j ≤ a · 10^k.
- (a + 1) · 10^k is the smallest one that is > v, for the same reason (it is at most 10^(j+1)).

The set of y with `rnd64 y = some v` is an interval (Uscale.rnd64_convex, proven in
lean/Uscale/Rnd64.lean) and contains v. So if any number with at most L significant digits
reads back as v, one of these two does, since the interval holds everything between that number
and v. The search tries L = 1, 2, … and stops at the first L where one of the two reads back.
That gives `IsShortest`:
- shortest: nothing with fewer digits read back at an earlier L;
- closest: every other number with L digits that reads back is at or beyond one of the two;
- tie_even: when both read back and are equally close, take the even count, a or a + 1. At the
  first L neither count has a trailing zero (it would have been found at L − 1), except
  a + 1 = 10 at L = 1, which cannot tie with 9 · 10^j (v = 9.5 · 10^j is not a double whose
  interval reaches 0.5 · 10^j). So the even count is the even d of `IsShortest.tie_even`.

The controls swap `readBack` (i), the tie rule (ii), or the whole choice (iii): there the
candidate is v correctly rounded to L digits, taken when it reads back. -/
def mode0Try (V : Variant) (v : ℚ) (s : Bool) (L : ℕ) : Option DtoaOut :=
  let k : ℤ := Int.log 10 v + 1 - L
  let ok (c : ℕ) : Bool := V.readBack (c * 10 ^ k) == some v
  if V.closest then
    let a := ⌊v / 10 ^ k⌋.toNat
    match ok a, ok (a + 1) with
    | true, true =>
      let below := v - a * 10 ^ k
      let above := (a + 1) * 10 ^ k - v
      let c := if below < above then a
        else if above < below then a + 1
        else if (a % 2 == 0) == V.tieEven then a else a + 1
      some (encode s c k)
    | true, false => some (encode s a k)
    | false, true => some (encode s (a + 1) k)
    | false, false => none
  else
    let c := (roundAt v k).toNat
    if ok c then some (encode s c k) else none

/-- Try L, L + 1, …, for `fuel` steps. Returns the output and the L where it stopped. -/
def mode0Search (V : Variant) (v : ℚ) (s : Bool) : ℕ → ℕ → Option (DtoaOut × ℕ)
  | 0, _ => none
  | fuel + 1, L =>
    match mode0Try V v s L with
    | some o => some (o, L)
    | none => mode0Search V v s fuel (L + 1)

/-- The mode 0 reference (`Mode0Spec`), with the L where the search stopped (0 for the special
values). The search goes on to 20 digits, defensively; main reports any L above 17. If nothing
up to 20 digits reads back, the digits say so, and the case is a mismatch. -/
def mode0Ref (V : Variant) (b : ℕ) : DtoaOut × ℕ :=
  match specialOut b with
  | some o => (o, 0)
  | none =>
    match mode0Search V (magnitude b) (signBit b) 20 1 with
    | some r => r
    | none => (⟨"<no candidate up to 20 digits>", 0, signBit b⟩, 21)

/-! ## Mode 2 -/

/-- The mode 2 reference (`Mode2Spec`). roundAt v k ≥ 1 here, since k ≤ Int.log 10 v. -/
def mode2Ref (V : Variant) (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let v := magnitude b
    let k := sigPlace v (V.sigDigits nd)
    encode (signBit b) (V.round2 v k).toNat k

/-! ## Mode 3 -/

/-- Above this place, roundAt gives 0 for every double, by `roundAt_magnitude_eq_zero`. The
reference does not compute 10^k there: the clamp cases have k = 2147482623. -/
def bigPlace : ℤ := 1100

theorem magnitude_lt {b : ℕ} (hb : expField b ≠ 2047) : magnitude b < 2 ^ (1024 : ℤ) := by
  have hf : fracField b < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have he : expField b < 2 ^ 11 := Nat.mod_lt _ (by positivity)
  have hm : mant b < 2 ^ 53 := by
    unfold mant; split_ifs <;> omega
  have hx : expo b ≤ 971 := by
    unfold expo; split_ifs <;> omega
  have hm' : (mant b : ℚ) < (2 : ℚ) ^ (53 : ℤ) := by
    rw [zpow_ofNat]; exact_mod_cast hm
  unfold magnitude
  calc (mant b : ℚ) * 2 ^ expo b ≤ (mant b : ℚ) * 2 ^ (971 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hx) (by positivity)
    _ < 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) := mul_lt_mul_of_pos_right hm' (by positivity)
    _ = 2 ^ (1024 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num

theorem roundAt_magnitude_eq_zero {b : ℕ} (hb : specialOut b = none) {k : ℤ}
    (hk : bigPlace ≤ k) : roundAt (magnitude b) k = 0 := by
  have he : expField b ≠ 2047 := by
    intro h; simp [specialOut, h] at hb
  have hv0 : 0 ≤ magnitude b := by unfold magnitude; positivity
  have hv := magnitude_lt he
  -- 2 · 2^1024 = 2^1025 ≤ 10^1025 ≤ 10^k.
  have h2 : (2 : ℚ) ^ (1024 + 1 : ℤ) = 2 ^ (1024 : ℤ) * 2 := zpow_add_one₀ two_ne_zero _
  have h210 : (2 : ℚ) ^ (1024 + 1 : ℤ) ≤ 10 ^ (1024 + 1 : ℤ) :=
    zpow_le_zpow_left₀ (by norm_num) (by norm_num) (by norm_num)
  have h10 : (10 : ℚ) ^ (1024 + 1 : ℤ) ≤ 10 ^ k :=
    zpow_le_zpow_right₀ (by norm_num) (le_trans (by norm_num [bigPlace]) hk)
  have hp : (0 : ℚ) < 10 ^ k := by positivity
  have hr0 : 0 ≤ magnitude b / 10 ^ k := by positivity
  have hr : magnitude b / 10 ^ k < 1 / 2 := by
    rw [div_lt_iff₀ hp]
    linarith
  have hfl : ⌊magnitude b / 10 ^ k⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hr0, by linarith⟩
  unfold roundAt roundHalfEven
  simp only [hfl, Int.cast_zero, sub_zero, hr, ↓reduceIte]

/-- roundAt (magnitude b) k, as `V.round3`, without computing 10^k beyond `bigPlace`. -/
def roundAtMag (V : Variant) (b : ℕ) (k : ℤ) : ℤ :=
  if bigPlace ≤ k then 0 else V.round3 (magnitude b) k

/-- For the reference, the shortcut is Spec.lean's roundAt. -/
theorem roundAtMag_eq {b : ℕ} (hb : specialOut b = none) (k : ℤ) :
    roundAtMag {} b k = roundAt (magnitude b) k := by
  unfold roundAtMag
  split_ifs with h
  · exact (roundAt_magnitude_eq_zero hb h).symm
  · rfl

/-- The mode 3 reference (`Mode3Spec`). -/
def mode3Ref (V : Variant) (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let k := -V.clamp nd
    let c := roundAtMag V b k
    if c = 0 then ⟨"", V.emptyDecpt k, signBit b⟩
    else encode (signBit b) c.toNat k

/-! ## Reading the cases, and comparing -/

structure Case where
  bits : ℕ
  mode : ℕ
  nd : ℤ
  dtoa : DtoaOut

/-- The reference output for a case, and for mode 0 the L where the search stopped. -/
def evalCase (V : Variant) (c : Case) : DtoaOut × ℕ :=
  match c.mode with
  | 0 => mode0Ref V c.bits
  | 2 => (mode2Ref V c.bits c.nd, 0)
  | _ => (mode3Ref V c.bits c.nd, 0)

def hexVal (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option ℕ :=
  match s.toList with
  | '0' :: 'x' :: ds@(_ :: _) => ds.foldlM (fun acc c => (hexVal c).map (acc * 16 + ·)) 0
  | _ => none

/-- The words of a line, split on spaces. -/
def words (s : String) : List String :=
  (s.toList.splitBy (fun a b => (a == ' ') == (b == ' '))).filterMap fun w =>
    if w.head? == some ' ' then none else some (String.ofList w)

def parseQuoted (s : String) : Option String :=
  match s.toList with
  | '"' :: rest => if rest.getLast? == some '"' then some (String.ofList rest.dropLast) else none
  | _ => none

/-- `0xBITS MODE NDIGITS "DIGITS" DECPT SIGN`, as `pycheck --batch` prints it. -/
def parseCase (line : String) : Option Case := do
  match words line with
  | [b, m, n, d, e, s] =>
    let bits ← parseHex b
    let mode ← m.toNat?
    let nd ← n.toInt?
    let digits ← parseQuoted d
    let decpt ← e.toInt?
    let sign ← match s with
      | "0" => some false
      | "1" => some true
      | _ => none
    if mode = 0 ∨ mode = 2 ∨ mode = 3 then
      some ⟨bits, mode, nd, ⟨digits, decpt, sign⟩⟩
    else none
  | _ => none

def hex64 (n : ℕ) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (16 - s.length) '0') ++ s

def showOut (o : DtoaOut) : String :=
  s!"(\"{o.digits}\", {o.decpt}, {if o.sign then 1 else 0})"

def showCase (c : Case) : String :=
  s!"{hex64 c.bits} mode {c.mode} ndigits {c.nd}"

def modes : List ℕ := [0, 2, 3]

def modeIndex (m : ℕ) : ℕ := if m = 0 then 0 else if m = 2 then 1 else 2

/-- The controls: each swaps exactly one piece of the reference. -/
def controls : List (String × Variant) :=
  [("(i)   rnd64 ties away from zero", { readBack := rnd64With roundHalfAway }),
   ("(ii)  mode 0 tie to the odd count", { tieEven := false }),
   ("(iii) mode 0 v rounded to L digits, not the closest", { closest := false }),
   ("(iv)  mode 3 ties away from zero", { round3 := fun v k => roundHalfAway (v / 10 ^ k) }),
   ("(v)   mode 3 empty decpt -ndigits + 1", { emptyDecpt := (· + 1) }),
   ("(vi)  mode 2 without max(1, ndigits)", { sigDigits := id }),
   ("(vii) mode 3 without the clamp", { clamp := id }),
   ("(viii) mode 2 ties away from zero", { round2 := fun v k => roundHalfAway (v / 10 ^ k) })]

def pad (n : ℕ) (s : String) : String :=
  String.ofList (List.replicate (n - s.length) ' ') ++ s

def main (args : List String) : IO UInt32 := do
  let some (path, withControls) := (match args with
    | [p] => some (p, true)
    | [p, "--no-controls"] => some (p, false)
    | _ => none) | do
      IO.eprintln "usage: lake env lean --run ../tools/SpecCheck.lean DTOA_FILE [--no-controls]"
      return 2
  let lines ← IO.FS.lines path
  let mut cases : Array Case := #[]
  let mut lineno := 0
  for line in lines do
    lineno := lineno + 1
    if line.isEmpty || line.startsWith "#" then continue
    match parseCase line with
    | some c => cases := cases.push c
    | none =>
      IO.eprintln s!"SpecCheck: {path}:{lineno}: cannot parse {line}"
      return 2
  IO.println s!"SpecCheck: {cases.size} cases from {path}"

  -- The reference.
  let t0 ← IO.monoMsNow
  let mut total := #[0, 0, 0]
  let mut bad := #[0, 0, 0]
  let mut shown := 0
  let mut past17 := 0
  let mut maxL := 0
  for c in cases do
    let i := modeIndex c.mode
    total := total.modify i (· + 1)
    let (r, L) := evalCase {} c
    maxL := max maxL L
    if L > 17 then
      past17 := past17 + 1
      IO.println s!"PAST 17 DIGITS {showCase c}: L = {L}, reference {showOut r}"
    if r != c.dtoa then
      bad := bad.modify i (· + 1)
      if shown < 20 then
        shown := shown + 1
        IO.println s!"MISMATCH {showCase c}: dtoa {showOut c.dtoa}, reference {showOut r}"
  let t1 ← IO.monoMsNow
  IO.println s!"reference: {t1 - t0} ms"
  IO.println s!"{pad 6 "mode"} {pad 8 "cases"} {pad 10 "mismatches"}"
  for m in modes do
    let i := modeIndex m
    IO.println s!"{pad 6 (toString m)} {pad 8 (toString total[i]!)} {pad 10 (toString bad[i]!)}"
  IO.println s!"mode 0: the longest search stopped at L = {maxL}; past 17 digits: {past17}"
  let refBad := bad.foldl (· + ·) 0

  -- The controls.
  let mut deadControls := 0
  if withControls then
    IO.println "controls (each must differ from dtoa on at least one case):"
    for (name, V) in controls do
      let t2 ← IO.monoMsNow
      let mut diff := #[0, 0, 0]
      let mut sample? : Option String := none
      for c in cases do
        let (r, _) := evalCase V c
        if r != c.dtoa then
          diff := diff.modify (modeIndex c.mode) (· + 1)
          if sample?.isNone then
            sample? := some s!"{showCase c}: dtoa {showOut c.dtoa}, control {showOut r}"
      let t3 ← IO.monoMsNow
      let n := diff.foldl (· + ·) 0
      if n = 0 then deadControls := deadControls + 1
      IO.println s!"  {name}: {n} differing cases (mode 0: {diff[0]!}, mode 2: {diff[1]!}, \
        mode 3: {diff[2]!}), {t3 - t2} ms{if n = 0 then "  CONTROL DID NOT FAIL" else ""}"
      if let some e := sample? then
        IO.println s!"      e.g. {e}"

  if refBad > 0 then
    IO.println s!"SpecCheck: FAIL, {refBad} mismatches against dtoa"
    return 1
  if deadControls > 0 then
    IO.println s!"SpecCheck: FAIL, {deadControls} controls never differ from dtoa"
    return 1
  IO.println "SpecCheck: OK, the reference matches dtoa on every case"
  return 0

end Uscale.SpecCheck

def main (args : List String) : IO UInt32 := Uscale.SpecCheck.main args
