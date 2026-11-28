/-
The twin of `digit_string` in c/uscale.c, which writes the decimal digits of a uint64 d into
a buffer and returns how many there are (D-32). The C writes them two at a time from the end
of a local 20-byte array, then copies them to the buffer. This file holds its twin, word by
word, and proves that it gives the specification's `digitString d` and `ndigits d`
(Spec.lean).

How the C writes: it starts at the end of the array, and while d ≥ 100 it writes the two
digits of r = d mod 100 before what it has written, then goes on with d / 100. The tens digit
is (r · 103) >> 10, which is r / 10 for r < 100. Then it writes the last one or two digits.
The length it returns is the number of characters written, and the copy moves them to buf
unchanged.

What this file proves:
* `digit_string_eq`: the twin returns (digitString d, ndigits d), for every d.
* `digit_string_loop_eq`: the pair loop prepends the digits of d, for every d.
* `digit_string_length_le`: for d < 2^64 at most 20 characters are written, so they fit the
  C's array.

Relies on: `digitString` and `ndigits` (Spec.lean). No `native_decide`.

An earlier form counted the digits first, from the bit length, and wrote straight into buf.
It ran fewer instructions but was slower on values of varying length: the C's bit length is a
binary search whose branches mispredict there (D-32).
-/
import Uscale.Spec

namespace Uscale

/-! ### The twin -/

/-- The last one or two digits, d < 100, written before `acc`: the `if (d >= 10)` and
`else if (d != 0)` branches after the loop. -/
def digit_string_tail (d : ℕ) (acc : List Char) : List Char :=
  if 10 ≤ d then
    let r := d
    let tens := r * 103 / 1024
    Char.ofNat (48 + tens) :: Char.ofNat (48 + (r - 10 * tens)) :: acc
  else if d ≠ 0 then Char.ofNat (48 + d) :: acc
  else acc

/-- The `while (d >= 100)` loop, then the tail. `acc` is what the C has written so far, from p
to the end of its array. Each step writes the units digit of r, then the tens digit before it. -/
def digit_string_loop (d : ℕ) (acc : List Char) : List Char :=
  if 100 ≤ d then
    let q := d / 100
    let r := d - 100 * q
    let tens := r * 103 / 1024
    digit_string_loop q (Char.ofNat (48 + tens) :: Char.ofNat (48 + (r - 10 * tens)) :: acc)
  else digit_string_tail d acc
termination_by d
decreasing_by omega

/-- `digit_string(d, buf)`: the string the C writes into buf, and the length it returns,
n = digits + 20 − p, the number of characters the loop wrote. -/
def digit_string (d : ℕ) : String × ℕ :=
  (String.ofList (digit_string_loop d []), (digit_string_loop d []).length)

/-! ### The digits -/

/-- The digits of d in ASCII, most significant first: the list behind `digitString d`. -/
def digitChars (d : ℕ) : List Char :=
  (Nat.digits 10 d).reverse.map fun i => Char.ofNat (48 + i)

/-- (r · 103) >> 10 is r / 10 for r < 100. -/
theorem pair_tens_eq : ∀ r < 100, r * 103 / 1024 = r / 10 := by decide

theorem digit_string_tail_eq {d : ℕ} (hd : d < 100) (acc : List Char) :
    digit_string_tail d acc = digitChars d ++ acc := by
  unfold digit_string_tail digitChars
  dsimp only
  split_ifs with h1 h2
  · rw [pair_tens_eq d hd, Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega : 0 < d / 10),
      show d / 10 / 10 = 0 by omega, Nat.digits_zero]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil]
    rw [show d / 10 % 10 = d / 10 by omega, show d - 10 * (d / 10) = d % 10 by omega]
  · rw [Nat.digits_of_lt 10 d h2 (by omega)]
    rfl
  · simp [show d = 0 by omega]

/-- The pair loop prepends the digits of d, for every d. -/
theorem digit_string_loop_eq (d : ℕ) (acc : List Char) :
    digit_string_loop d acc = digitChars d ++ acc := by
  induction d using Nat.strong_induction_on generalizing acc with
  | _ d ih =>
    rw [digit_string_loop]
    dsimp only
    split_ifs with h
    · rw [ih (d / 100) (by omega), pair_tens_eq _ (by omega)]
      unfold digitChars
      rw [Nat.digits_def' (by norm_num : 1 < 10) (by omega : 0 < d),
        Nat.digits_def' (by norm_num) (by omega : 0 < d / 10),
        show d / 10 / 10 = d / 100 by omega]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [show (d - 100 * (d / 100)) / 10 = d / 10 % 10 by omega,
        show d - 100 * (d / 100) - 10 * (d / 10 % 10) = d % 10 by omega]
    · exact digit_string_tail_eq (by omega) acc

/-! ### The C function -/

/-- `digit_string` writes digitString d and returns ndigits d. -/
theorem digit_string_eq (d : ℕ) : digit_string d = (digitString d, ndigits d) := by
  have h := digit_string_loop_eq d []
  rw [List.append_nil] at h
  rw [digit_string, h]
  refine Prod.ext rfl ?_
  simp [digitChars, ndigits]

/-- For d < 2^64 the C writes at most 20 characters: they fit its array `digits[20]`. -/
theorem digit_string_length_le {d : ℕ} (h : d < 2 ^ 64) : (digit_string d).2 ≤ 20 := by
  rw [digit_string_eq]
  exact (Nat.digits_length_le_iff (by norm_num) d).mpr (lt_of_lt_of_le h (by norm_num))

/-! ### Evaluated cases

The twin, run by the kernel, against the specification and the expected literals. -/

example : digit_string 0 = ("", 0) := by decide +kernel
example : digit_string 1 = ("1", 1) := by decide +kernel
example : digit_string 9 = ("9", 1) := by decide +kernel
example : digit_string 10 = ("10", 2) := by decide +kernel
example : digit_string 99 = ("99", 2) := by decide +kernel
example : digit_string 100 = ("100", 3) := by decide +kernel
example : digit_string (10 ^ 8 - 1) = ("99999999", 8) := by decide +kernel
example : digit_string (10 ^ 8) = ("100000000", 9) := by decide +kernel
example : digit_string (10 ^ 8 + 1) = ("100000001", 9) := by decide +kernel
example : digit_string (10 ^ 16 - 1) = ("9999999999999999", 16) := by decide +kernel
example : digit_string (10 ^ 16 + 1) = ("10000000000000001", 17) := by decide +kernel
example : digit_string (10 ^ 17 - 1) = ("99999999999999999", 17) := by decide +kernel
example : digit_string (10 ^ 18) = ("1000000000000000000", 19) := by decide +kernel
example : digit_string (2 ^ 64 - 1) = ("18446744073709551615", 20) := by decide +kernel

example : ∀ d ∈ [0, 1, 9, 10, 99, 100, 10 ^ 8 - 1, 10 ^ 8, 10 ^ 8 + 1, 10 ^ 16 - 1,
    10 ^ 16 + 1, 10 ^ 17 - 1, 10 ^ 18, 2 ^ 64 - 1],
    digit_string d = (digitString d, ndigits d) := by
  decide +kernel

end Uscale
