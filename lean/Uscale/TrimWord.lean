/-
The word-level twins of `trim_step` and `trim_zeros` in c/uscale.c, which cut the trailing
decimal zeros of a uint64. The C does not test x % 10^n == 0 and then divide. It multiplies x
by 5^-n mod 2^64, rotates the product right by n bits, and compares the result with
(2^64 − 1) / 10^n. When 10^n divides x, the rotated product is x / 10^n. gcc already compiles
`x % 10^n == 0` to this test, so the C keeps the rotated product as the quotient instead of
paying a second multiply for the division (D-37).

How the test works, with M = 2^64 and m = x · 5^-n mod M. If x = 10^n · y, then m = 2^n · y,
which rotates to y ≤ (M − 1) / 10^n. Otherwise, if the low n bits of m are not all zero, they
rotate to the top and the result is at least 2^(64 − n), above the bound because 10^n > 2^n.
If they are, m = 2^n · q, and 10^n · q = m · 5^n ≡ x (mod M); so q ≤ (M − 1) / 10^n would
make 10^n · q < M, hence x = 10^n · q.

What this file proves:
* `rotr64_eq`: for m < 2^64 and 1 ≤ n ≤ 63, the rotation is m / 2^n + (m mod 2^n) · 2^(64 − n).
* `trim_test_of_inv`: the test above, for any 1 ≤ n ≤ 63 and any inverse of 5^n mod 2^64.
* `trim_test`: for n = 1, 2, 4, 8 and x < 2^64, the rotated product is at most
  `uscale_div10[n]` exactly when 10^n divides x, and then it is x / 10^n.
* `trim_step_word_eq`, `trim_zeros_word_eq`: for inputs below 2^64 the twins equal
  UnroundedOps.lean's `trim_step` and `trim_zeros`. So every theorem about those
  (`trim_step_spec`, `trim_zeros_spec`, `trim_zeros_value`, `trim_zeros_twice`) holds for the
  C as it is.

Relies on: `trim_step` and `trim_zeros` (UnroundedOps.lean). The eight table entries are
checked by `decide +kernel`. No `native_decide`.
-/
import Uscale.UnroundedOps

namespace Uscale

/-! ### The twins -/

/-- `uscale_inv5[n]`: 5^-n mod 2^64, the inverse of 5^n in uint64 arithmetic, for n = 1, 2, 4
and 8. The C's other entries are 0 and never read. -/
def trimInv5 (n : ℕ) : ℕ :=
  match n with
  | 1 => 0xcccccccccccccccd
  | 2 => 0x8f5c28f5c28f5c29
  | 4 => 0xd288ce703afb7e91
  | 8 => 0xc767074b22e90e21
  | _ => 0

/-- `uscale_div10[n]`: (2^64 − 1) / 10^n, the largest uint64 quotient by 10^n, for n = 1, 2,
4 and 8. The C's other entries are 0 and never read. -/
def trimDiv10 (n : ℕ) : ℕ :=
  match n with
  | 1 => 0x1999999999999999
  | 2 => 0x28f5c28f5c28f5c
  | 4 => 0x68db8bac710cb
  | 8 => 0x2af31dc461
  | _ => 0

/-- `m >> n | m << (64 - n)` on a uint64 m: m rotated right by n bits. The left shift drops the
bits at 2^64 and above. -/
def rotr64 (m n : ℕ) : ℕ :=
  m >>> n ||| (m <<< (64 - n)) % 2 ^ 64

/-- `trim_step(n, xp)`: multiply by 5^-n, rotate right by n, and if the result is at most
(2^64 − 1) / 10^n, it is the quotient by 10^n. -/
def trim_step_word (n : ℕ) (xp : ℕ × ℤ) : ℕ × ℤ :=
  let m := xp.1 * trimInv5 n % 2 ^ 64
  let q := rotr64 m n
  if q ≤ trimDiv10 n then (q, xp.2 + n) else xp

/-- `trim_zeros(x, p)`: the same test for n = 1 written out, returning (x, p) when it fails,
then the checks for 8, 4, 2 and 1. -/
def trim_zeros_word (x : ℕ) (p : ℤ) : ℕ × ℤ :=
  let m := x * trimInv5 1 % 2 ^ 64
  let q := rotr64 m 1
  if q > trimDiv10 1 then (x, p)
  else trim_step_word 1 (trim_step_word 2 (trim_step_word 4 (trim_step_word 8 (q, p + 1))))

/-! ### The rotation -/

/-- The OR is of two disjoint bit ranges, so it is a sum: the high bits of m move down, and
its low n bits move to the top. -/
theorem rotr64_eq {m n : ℕ} (hm : m < 2 ^ 64) (h1 : 1 ≤ n) (h63 : n ≤ 63) :
    rotr64 m n = m / 2 ^ n + m % 2 ^ n * 2 ^ (64 - n) := by
  have hM : (2 : ℕ) ^ 64 = 2 ^ (64 - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hlo : m / 2 ^ n < 2 ^ (64 - n) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hM]; exact hm
  have hhi : (m <<< (64 - n)) % 2 ^ 64 = m % 2 ^ n * 2 ^ (64 - n) := by
    rw [Nat.shiftLeft_eq, hM, mul_comm (2 ^ (64 - n)), Nat.mul_mod_mul_right]
  unfold rotr64
  rw [hhi, Nat.shiftRight_eq_div_pow, Nat.lor_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, add_comm]

/-! ### The test -/

/-- The test for any 1 ≤ n ≤ 63 and any inverse `inv` of 5^n mod 2^64, with the bound
(2^64 − 1) / 10^n. -/
theorem trim_test_of_inv {n inv : ℕ} (h1 : 1 ≤ n) (h63 : n ≤ 63)
    (hinv : 5 ^ n * inv % 2 ^ 64 = 1) {x : ℕ} (hx : x < 2 ^ 64) :
    (rotr64 (x * inv % 2 ^ 64) n ≤ (2 ^ 64 - 1) / 10 ^ n ↔ x % 10 ^ n = 0) ∧
      (x % 10 ^ n = 0 → rotr64 (x * inv % 2 ^ 64) n = x / 10 ^ n) := by
  have h10 : (10 : ℕ) ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
  have hrot := rotr64_eq (Nat.mod_lt (x * inv) (by positivity : 0 < 2 ^ 64)) h1 h63
  -- 10^n divides x: x = 10^n · y, and m = 2^n · y rotates to y.
  have hdiv : x % 10 ^ n = 0 → rotr64 (x * inv % 2 ^ 64) n = x / 10 ^ n := by
    intro h
    obtain ⟨y, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    have hy : 2 ^ n * y < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.pow_le_pow_left (by norm_num) n)) hx
    have hm : 10 ^ n * y * inv % 2 ^ 64 = 2 ^ n * y := by
      rw [h10, show 2 ^ n * 5 ^ n * y * inv = 2 ^ n * y * (5 ^ n * inv) by ring, Nat.mul_mod,
        hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hy]
    rw [hrot, hm, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right, zero_mul,
      add_zero, Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨⟨fun hle => ?_, fun h => ?_⟩, hdiv⟩
  · -- The bound is below 2^(64 − n), so the low n bits of m are zero: m = 2^n · q.
    have hb : (2 ^ 64 - 1) / 10 ^ n < 2 ^ (64 - n) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc 2 ^ 64 - 1 < 2 ^ 64 := by omega
        _ = 2 ^ (64 - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (64 - n) * 10 ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) n)
    rw [hrot] at hle
    have hlow : x * inv % 2 ^ 64 % 2 ^ n = 0 := by
      by_contra hne
      have : 2 ^ (64 - n) ≤ x * inv % 2 ^ 64 % 2 ^ n * 2 ^ (64 - n) :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      exact absurd hle (not_le.mpr (lt_of_lt_of_le hb (le_trans this (Nat.le_add_left _ _))))
    rw [hlow, zero_mul, add_zero] at hle
    have hmq : x * inv % 2 ^ 64 = 2 ^ n * (x * inv % 2 ^ 64 / 2 ^ n) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlow)).symm
    generalize x * inv % 2 ^ 64 / 2 ^ n = q at hle hmq
    -- 10^n · q = m · 5^n is at most 2^64 − 1, and it is x mod 2^64.
    have hq : 10 ^ n * q < 2 ^ 64 := by
      have := (Nat.le_div_iff_mul_le (by positivity)).mp hle
      rw [mul_comm]; omega
    have hx' : x * inv % 2 ^ 64 * 5 ^ n % 2 ^ 64 = x := by
      rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, mul_comm inv, hinv, mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt hx]
    rw [hmq, show 2 ^ n * q * 5 ^ n = 10 ^ n * q by rw [h10]; ring, Nat.mod_eq_of_lt hq] at hx'
    rw [← hx']
    exact Nat.mul_mod_right _ _
  · rw [hdiv h]
    exact Nat.div_le_div_right (by omega)

/-- `uscale_inv5[n]` is the inverse of 5^n mod 2^64. -/
theorem trimInv5_spec {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    5 ^ n * trimInv5 n % 2 ^ 64 = 1 := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

/-- `uscale_div10[n]` is (2^64 − 1) / 10^n. -/
theorem trimDiv10_eq {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    trimDiv10 n = (2 ^ 64 - 1) / 10 ^ n := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The C's test: for n = 1, 2, 4 or 8 and a uint64 x, the rotated product is at most
`uscale_div10[n]` exactly when 10^n divides x, and then it is x / 10^n. -/
theorem trim_test {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) {x : ℕ} (hx : x < 2 ^ 64) :
    (rotr64 (x * trimInv5 n % 2 ^ 64) n ≤ trimDiv10 n ↔ x % 10 ^ n = 0) ∧
      (x % 10 ^ n = 0 → rotr64 (x * trimInv5 n % 2 ^ 64) n = x / 10 ^ n) := by
  rw [trimDiv10_eq hn]
  exact trim_test_of_inv (by omega) (by omega) (trimInv5_spec hn) hx

/-! ### The twins are `trim_step` and `trim_zeros` -/

/-- A check does not raise x, so a uint64 stays one. -/
theorem trim_step_fst_le (n : ℕ) (xp : ℕ × ℤ) : (trim_step n xp).1 ≤ xp.1 := by
  unfold trim_step
  split_ifs
  · exact Nat.div_le_self _ _
  · exact le_rfl

theorem trim_step_word_eq (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (xp : ℕ × ℤ)
    (hx : xp.1 < 2 ^ 64) : trim_step_word n xp = trim_step n xp := by
  obtain ⟨h1, h2⟩ := trim_test hn hx
  unfold trim_step_word trim_step
  dsimp only
  by_cases h : xp.1 % 10 ^ n = 0
  · rw [ite_eq_left (h1.mpr h), ite_eq_left h, h2 h]
  · rw [ite_eq_right (mt h1.mp h), ite_eq_right h]

theorem trim_zeros_word_eq (x : ℕ) (p : ℤ) (hx : x < 2 ^ 64) :
    trim_zeros_word x p = trim_zeros x p := by
  obtain ⟨h1, h2⟩ := trim_test (n := 1) (Or.inl rfl) hx
  rw [pow_one] at h1 h2
  unfold trim_zeros_word trim_zeros
  dsimp only
  by_cases h : x % 10 = 0
  · rw [ite_eq_right (not_lt.mpr (h1.mpr h)), ite_eq_right (not_not.mpr h), h2 h]
    have b0 : (x / 10, p + 1).1 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
    have b8 := lt_of_le_of_lt (trim_step_fst_le 8 _) b0
    have b4 := lt_of_le_of_lt (trim_step_fst_le 4 _) b8
    have b2 := lt_of_le_of_lt (trim_step_fst_le 2 _) b4
    rw [trim_step_word_eq 8 (by decide) _ b0, trim_step_word_eq 4 (by decide) _ b8,
      trim_step_word_eq 2 (by decide) _ b4, trim_step_word_eq 1 (by decide) _ b2]
  · rw [ite_eq_left (lt_of_not_ge (mt h1.mp h)), ite_eq_left h]

/-! ### Edge values -/

example : trim_zeros_word 1 0 = (1, 0) := by decide +kernel
example : trim_zeros_word 10 0 = (1, 1) := by decide +kernel
example : trim_zeros_word 100 (-5) = (1, -3) := by decide +kernel
example : trim_zeros_word 120 0 = (12, 1) := by decide +kernel
example : trim_zeros_word (10 ^ 8) 0 = (1, 8) := by decide +kernel
example : trim_zeros_word (10 ^ 16) 0 = (1, 16) := by decide +kernel
example : trim_zeros_word (3 * 10 ^ 16) (-20) = (3, -4) := by decide +kernel
example : trim_zeros_word (2 ^ 64 - 1) 0 = (2 ^ 64 - 1, 0) := by decide +kernel
-- 2^64 − 6: its quotient by 10 is uscale_div10[1] itself, the edge of the comparison.
example : trim_zeros_word 18446744073709551610 0 = (1844674407370955161, 1) := by decide +kernel
example : trim_zeros_word (5 ^ 20) 0 = (5 ^ 20, 0) := by decide +kernel
example : trim_zeros_word (2 ^ 60) 0 = (2 ^ 60, 0) := by decide +kernel
-- A multiple of 5^8 that 10 does not divide.
example : trim_zeros_word (3 * 5 ^ 8) 0 = (3 * 5 ^ 8, 0) := by decide +kernel
example : trim_zeros_word (10 ^ 19) 0 = trim_zeros (10 ^ 19) 0 := by decide +kernel

end Uscale
