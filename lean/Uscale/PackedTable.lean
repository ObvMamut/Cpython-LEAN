/-
The packed table (D-27): c/uscale_pow10.h stores every 16th entry of pm in full, 5^r for
r ≤ 27 and a 2-bit correction for each entry, and the C rebuilds the entry for 10^p from
them (`pow10_entry` in c/uscale.c). This file holds the twin of that C function, word by
word, and proves it gives `pmHi p` and `pmLo p` (FastTable.lean) for every p ∈ [−308, 341].

The range is the p the C asks for: Short's p ∈ [−292, 324], FixedWidth's [−307, 341] and mode
3's fast path, all of them p with `shiftOk` (FastRange.lean), which requires p ∈ [−308, 341].
For p > 341 the shift s is at most −2 for every e that unpack64 returns, and for p < −308 it
is at least 64, so no uscale call needs them.

How the C rebuilds pm(p) = ⌈10^p / 2^pe(p)⌉ (Table.lean):
* 0 ≤ p ≤ 27. 10^p = 5^p · 2^p with 5^p < 2^63, so pm(p) = 5^p · 2^(127 − (lp − p)) is a
  multiple of 2^64: hi = 5^p · 2^(63 − (lp − p)) and lo = 0, with lp = log2_pow10 p.
* Otherwise, i = p + 308 = 16q + r with r < 16, and b = p − r is a base. With
  t = log2_pow10 p − log2_pow10 b − r, the 192-bit product pm(b) · 5^r shifted right by t
  is within one of pm(p), and the table's 2-bit fix (0, 1 or 2) gives pm(p) = floor + fix − 1.
  Then hi = ⌈pm / 2^64⌉ is the high word plus one if the low word L is not zero, and
  lo = hi · 2^64 − pm is −L mod 2^64.

What this file proves:
* `pow10_entry_eq`: for every p ∈ [−308, 341], the twin gives (pmHi p, pmLo p). The kernel
  checks the 650 entries (`entriesOk_all`), the same way FastTable.lean checks hi < 2^64
  (`hiFits_all`). Each check runs the twin word by word, so it also covers the C's
  carries, the packed read of the fix and the shift by t.
* The same check gives every C shift count in [0, 63], so the shifts are defined
  (`packShift_range`).
* `fixRead_eq`: the C's read of a packed word, (word >> 2j) & 3, is the correction, proved
  for any k-entry packing whose corrections are below 4 (`packFix_digit`), so the kernel
  checks each entry with its own correction only.

Relies on: `pmNat`, `pmHi` and `pmLo` (Table.lean, FastTable.lean), the word twins
`uscale_mul64` and `sub64` (Fast.lean), `log2_pow10` (Logs.lean). No `native_decide`.
-/
import Uscale.Fast
import Uscale.Logs

namespace Uscale

/-! ### The three arrays of c/uscale_pow10.h -/

/-- `uscale_pow10_base[q]`, q ≤ 40: pm at p = −308 + 16q, the full 128-bit entry. The C
stores it as {high word, low word}. -/
def pmBase (q : ℕ) : ℕ := pmNat (-308 + 16 * (q : ℤ))

/-- `uscale_pow5[r]` = 5^r, r ≤ 27. -/
def pow5Word (r : ℕ) : ℕ := 5 ^ r

/-- For i = p + 308 = 16q + r: r, the distance from p down to its base. -/
def packR (p : ℤ) : ℕ := (p + 308).toNat % 16

/-- The shift from the base's scale to p's: t = log2_pow10 p − log2_pow10 (p − r) − r. -/
def packShift (p : ℤ) : ℤ := log2_pow10 p - log2_pow10 (p - packR p) - packR p

/-- ⌊pm(b) · 5^r / 2^t⌋, the part of the entry the C computes. -/
def pmFloor (p : ℤ) : ℕ :=
  pmBase ((p + 308).toNat / 16) * pow5Word (packR p) / 2 ^ (packShift p).toNat

/-- The correction: pm(p) = pmFloor p + pmFix p − 1. The kernel check shows pmFix p ≤ 2. -/
def pmFix (p : ℤ) : ℕ := pmNat p + 1 - pmFloor p

/-- Correction number i, for p = i − 308; 0 past the table. -/
def fixAt (i : ℕ) : ℕ := if i ≤ 649 then pmFix ((i : ℤ) - 308) else 0

/-- `packFix i k`: corrections i, …, i + k − 1, two bits each, the first in the low bits. -/
def packFix (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => fixAt i + 4 * packFix (i + 1) k

/-- `uscale_pow10_fix[w]`, w ≤ 20: corrections 32w to 32w + 31. -/
def fixWord (w : ℕ) : ℕ := packFix (32 * w) 32

/-! ### The C function -/

/-- The C's read of correction i, `(uscale_pow10_fix[i / 32] >> (i % 32 * 2)) & 3`. -/
def fixRead (i : ℕ) : ℕ := (fixWord (i / 32) >>> (i % 32 * 2)) &&& 3

/-- The rebuilt path of `pow10_entry(p, lp)` (c/uscale.c), line by line on 64-bit words,
given c, the correction the C reads for p. A C shift of a uint64_t is `<<<` then mod 2^64,
and a C sum is mod 2^64. -/
def pow10_rebuild (p lp : ℤ) (c : ℕ) : ℕ × ℕ :=
  let i := (p + 308).toNat
  let r := i % 16
  let t := (lp - log2_pow10 (p - r) - r).toNat
  let f := pow5Word r
  let fix := sub64 c 1
  let w2 := (uscale_mul64 (pmBase (i / 16) / 2 ^ 64) f).1
  let w1 := (uscale_mul64 (pmBase (i / 16) / 2 ^ 64) f).2
  let carry := (uscale_mul64 (pmBase (i / 16) % 2 ^ 64) f).1
  let w0 := (uscale_mul64 (pmBase (i / 16) % 2 ^ 64) f).2
  let w1 := (w1 + carry) % 2 ^ 64
  let w2 := (w2 + if w1 < carry then 1 else 0) % 2 ^ 64
  let hi := ((w2 <<< (63 - t) <<< 1) % 2 ^ 64) ||| (w1 >>> t)
  let lo := ((w1 <<< (63 - t) <<< 1) % 2 ^ 64) ||| (w0 >>> t)
  let lo := (lo + fix) % 2 ^ 64
  let hi := (hi + (if lo < fix then 1 else 0) + (2 ^ 64 - (fix >>> 63))) % 2 ^ 64
  ((hi + if lo ≠ 0 then 1 else 0) % 2 ^ 64, sub64 0 lo)

/-- `pow10_entry` with the correction for entry i given by `fix i`. -/
def pow10_entry_with (p lp : ℤ) (fix : ℕ → ℕ) : ℕ × ℕ :=
  if 0 ≤ p ∧ p ≤ 27 then
    ((pow5Word p.toNat <<< (63 - (lp - p)).toNat) % 2 ^ 64, 0)
  else
    pow10_rebuild p lp (fix (p + 308).toNat)

/-- Lean twin of `pow10_entry(p, lp)` (c/uscale.c): the table entry for 10^p in Cox's form,
(hi, lo) with pm = hi · 2^64 − lo. The small powers, 0 ≤ p ≤ 27, are a shift of 5^p; the
others are rebuilt (`pow10_rebuild`) with the correction read from the packed words. -/
def pow10_entry (p lp : ℤ) : ℕ × ℕ := pow10_entry_with p lp fixRead

/-! ### The packed read -/

/-- Digit j of `packFix i k` in base 4 is correction i + j, when every correction is below 4. -/
theorem packFix_digit (hf : ∀ m, fixAt m < 4) (i k j : ℕ) (hj : j < k) :
    packFix i k / 4 ^ j % 4 = fixAt (i + j) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    simp only [packFix]
    have h4 := hf i
    rcases j with _ | j
    · simp only [pow_zero, Nat.div_one, Nat.add_zero]
      omega
    · rw [pow_succ', ← Nat.div_div_eq_div_mul,
        show (fixAt i + 4 * packFix (i + 1) k) / 4 = packFix (i + 1) k by omega,
        ih (i + 1) j (by omega)]
      congr 1
      omega

/-- The C's read of the packed words gives correction i. -/
theorem fixRead_eq (hf : ∀ m, fixAt m < 4) (i : ℕ) : fixRead i = fixAt i := by
  unfold fixRead fixWord
  rw [Nat.shiftRight_eq_div_pow, show (3 : ℕ) = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul', show ((2 : ℕ) ^ 2) = 4 from rfl,
    packFix_digit hf (32 * (i / 32)) 32 (i % 32) (Nat.mod_lt _ (by norm_num))]
  congr 1
  omega

/-! ### The kernel check -/

/-- The C's shift counts are in [0, 63]: 63 − (lp − p) on the small powers, and t and
63 − t on the rebuilt path. -/
def packShiftOk (p : ℤ) : Bool :=
  if 0 ≤ p ∧ p ≤ 27 then 0 ≤ log2_pow10 p - p ∧ log2_pow10 p - p ≤ 63
  else 0 ≤ packShift p ∧ packShift p ≤ 63

/-- Entry p: its shift is defined, its correction fits in two bits, and with that correction
the C's words are {pmHi p, pmLo p}. -/
def entryOk (p : ℤ) : Bool :=
  packShiftOk p && decide (fixAt (p + 308).toNat < 4) &&
    pow10_entry_with p (log2_pow10 p) fixAt == (pmHi p, pmLo p)

/-- `entriesOk lo k = true`: entries lo, …, lo + k − 1 pass. -/
def entriesOk (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => entryOk (lo + k) && entriesOk lo k

theorem entriesOk_spec {lo : ℤ} {k : ℕ} (h : entriesOk lo k = true) {i : ℕ} (hi : i < k) :
    entryOk (lo + i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [entriesOk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Checked by the kernel: the 650 entries for p ∈ [−308, 341]. -/
theorem entriesOk_all : entriesOk (-308) 650 = true := by decide +kernel

theorem entryOk_of_range {p : ℤ} (h1 : -308 ≤ p) (h2 : p ≤ 341) : entryOk p = true := by
  have := entriesOk_spec entriesOk_all (i := (p + 308).toNat) (by omega)
  rwa [show (-308 : ℤ) + ((p + 308).toNat : ℕ) = p by omega] at this

/-- Every correction fits in two bits; past the table, fixAt is 0. -/
theorem fixAt_lt (m : ℕ) : fixAt m < 4 := by
  by_cases hm : m ≤ 649
  · have h := entryOk_of_range (p := (m : ℤ) - 308) (by omega) (by omega)
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' := h.1.2
    rwa [show ((m : ℤ) - 308 + 308).toNat = m by omega] at h'
  · simp [fixAt, hm]

/-- **The packed table is the table**: for p ∈ [−308, 341], the C's rebuilt entry is
{pmHi p, pmLo p}, the entry the proofs of Fast.lean use. -/
theorem pow10_entry_eq {p : ℤ} (h1 : -308 ≤ p) (h2 : p ≤ 341) :
    pow10_entry p (log2_pow10 p) = (pmHi p, pmLo p) := by
  have h := entryOk_of_range h1 h2
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq] at h
  unfold pow10_entry
  rw [show fixRead = fixAt from funext (fixRead_eq fixAt_lt)]
  exact h.2

/-- The C's shifts are defined: for p ∈ [−308, 341], the small powers shift 5^p left by
63 − (lp − p) ∈ [0, 63], and the rebuilt path shifts by t ∈ [0, 63] and 63 − t. -/
theorem packShift_range {p : ℤ} (h1 : -308 ≤ p) (h2 : p ≤ 341) :
    (0 ≤ p ∧ p ≤ 27 → 0 ≤ log2_pow10 p - p ∧ log2_pow10 p - p ≤ 63) ∧
      (¬(0 ≤ p ∧ p ≤ 27) → 0 ≤ packShift p ∧ packShift p ≤ 63) := by
  have h := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (entryOk_of_range h1 h2)).1
  have h' := h.1
  unfold packShiftOk at h'
  constructor
  · intro hs
    simpa [hs] using h'
  · intro hs
    simpa [hs] using h'

end Uscale
