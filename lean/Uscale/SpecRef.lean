/-
The references for modes 0, 2 and 3: one computable output per pattern, built from Spec.lean's
definitions only, and proven to be the one output that the contract allows.

tools/SpecCheck.lean compares dtoa's output with these references on concrete floats. With the
theorems here, "the reference equals dtoa's output" on a case is the same as "dtoa's output
satisfies Mode0Spec, Mode2Spec or Mode3Spec" on that case (`mode0Spec_iff`, `mode2Spec_iff`,
`mode3Spec_iff`). The check is then a proven decision procedure for the statements, not a
second implementation that happens to agree with them.

What the file defines and proves, in order:
1. `mode0_ref`, `mode2_ref`, `mode3_ref` (and `mode0_ref_at`, which also returns the number of
   digits L where the mode 0 search stopped).
2. Modes 2 and 3: `mode2_ref_spec`, `mode3_ref_spec`, and the converse, since `Encodes`
   determines the output (`encodes_unique`).
3. Mode 0, one step of the search at L digits: the two candidates a · 10^k and (a + 1) · 10^k,
   a = ⌊v / 10^k⌋, k = j + 1 − L, are the nearest numbers with at most L significant digits on
   either side of v (`SpecRef.le_cand`, `SpecRef.cand_le`). So if no candidate reads back,
   nothing with L digits or fewer does (`SpecRef.cand_of_rt`, by `rnd64_convex`), and at the
   first L where one does, the chosen one is `IsShortest` (`SpecRef.isShortest_of_choice`). One
   tie needs the double itself: 9.5 · 10^k is never a double whose interval holds both 9 · 10^k
   and 10 · 10^k (`SpecRef.no_tie`).
4. 17 digits always suffice (`SpecRef.rt_seventeen`): at L = 17 the step 10^k is narrower than
   the round trip interval, because 2^53 < 10^16. So the search, which goes to 20 digits, always
   stops, at L ≤ 17 (`SpecRef.mode0_search_spec`, `mode0_ref_at_le`).
5. `mode0_ref_spec`, for every pattern, with no hypothesis, and `mode0Spec_iff`, by
   `isShortest_unique`.
6. `Decidable` instances for the three statements, by the three `iff`s.

What it relies on: Spec.lean, Rnd64.lean (`rnd64_convex`, `rnd64_eq_some_iff`,
`rnd64_magnitude`, `isShortest_unique`, `eq_of_mul_zpow_eq`, the midpoints), Exact.lean
(`strip_zeros`, `strip_zeros_spec`) and Mathlib. Over ℤ, ℕ and ℚ only. No `sorry`, no
`native_decide`, and no axiom beyond propext, Classical.choice and Quot.sound.

What it does not say: anything about dtoa.c or the C. The references are Lean functions; that
dtoa agrees with them on the checked cases is a computation in tools/SpecCheck.lean, and says
nothing about the cases that were not checked.
-/
import Uscale.Rnd64
import Uscale.Exact

namespace Uscale

/-! ## 1. The references -/

/-- The `DtoaOut` for c · 10^k with sign s: strip the trailing zeros of c, then
decpt = exponent + number of digits. For c > 0 it is the only output that `Encodes s (c · 10^k)`
(`encodes_ref_encode`, `encodes_unique`). -/
def ref_encode (s : Bool) (c : ℕ) (k : ℤ) : DtoaOut :=
  let r := strip_zeros c k
  ⟨digitString r.1, r.2 + ndigits r.1, s⟩

/-- One step of the mode 0 search, at L significant digits, for the positive double v: with
j = Int.log 10 v, k = j + 1 − L and a = ⌊v / 10^k⌋, try a · 10^k and (a + 1) · 10^k. Take the
closest one that reads back as v; on a tie, the even count. `none` if neither reads back. -/
def mode0_try (v : ℚ) (s : Bool) (L : ℕ) : Option DtoaOut :=
  let k : ℤ := Int.log 10 v + 1 - L
  let ok (c : ℕ) : Bool := rnd64 (c * 10 ^ k) == some v
  let a := ⌊v / 10 ^ k⌋.toNat
  match ok a, ok (a + 1) with
  | true, true =>
    let below := v - a * 10 ^ k
    let above := (a + 1) * 10 ^ k - v
    let c := if below < above then a
      else if above < below then a + 1
      else if a % 2 = 0 then a else a + 1
    some (ref_encode s c k)
  | true, false => some (ref_encode s a k)
  | false, true => some (ref_encode s (a + 1) k)
  | false, false => none

/-- Try L, L + 1, …, for `fuel` steps. Returns the output and the L where it stopped. -/
def mode0_search (v : ℚ) (s : Bool) : ℕ → ℕ → Option (DtoaOut × ℕ)
  | 0, _ => none
  | fuel + 1, L =>
    match mode0_try v s L with
    | some o => some (o, L)
    | none => mode0_search v s fuel (L + 1)

/-- The mode 0 reference, with the L where the search stopped (0 for the special values). The
search goes to 20 digits; `mode0_ref_at_le` proves that it always stops at L ≤ 17, so the
fallback after it is never used. -/
def mode0_ref_at (b : ℕ) : DtoaOut × ℕ :=
  match specialOut b with
  | some o => (o, 0)
  | none =>
    match mode0_search (magnitude b) (signBit b) 20 1 with
    | some r => r
    | none => (⟨"<no candidate up to 20 digits>", 0, signBit b⟩, 21)

/-- The mode 0 reference: the one output that satisfies `Mode0Spec b` (`mode0Spec_iff`). -/
def mode0_ref (b : ℕ) : DtoaOut := (mode0_ref_at b).1

/-- The mode 2 reference: the one output that satisfies `Mode2Spec b nd` (`mode2Spec_iff`). -/
def mode2_ref (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let v := magnitude b
    let k := sigPlace v (max 1 nd)
    ref_encode (signBit b) (roundAt v k).toNat k

/-- From this place up, roundAt gives 0 for every finite double (`roundAt_magnitude_eq_zero`).
mode3_ref does not compute 10^k there: after the clamp, k can be 2147482623. -/
def big_place : ℤ := 1100

/-- The mode 3 reference: the one output that satisfies `Mode3Spec b nd` (`mode3Spec_iff`). -/
def mode3_ref (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let k := -clampNdigits nd
    let c := if big_place ≤ k then 0 else roundAt (magnitude b) k
    if c = 0 then ⟨"", k, signBit b⟩
    else ref_encode (signBit b) c.toNat k

/-! ## 2. Facts for the proofs -/

namespace SpecRef

/-- What `specialOut b = none` says: b is finite and nonzero. -/
theorem finite_of_specialOut {b : ℕ} (hs : specialOut b = none) :
    expField b < 2047 ∧ 0 < mant b := by
  have hlt : expField b < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
  unfold specialOut at hs
  by_cases h1 : expField b = 2047
  · rw [ite_eq_left h1] at hs; cases hs
  · rw [ite_eq_right h1] at hs
    by_cases h2 : mant b = 0
    · rw [ite_eq_left h2] at hs; cases hs
    · exact ⟨by omega, by omega⟩

/-- The output of c · 10^k, c > 0, encodes it. -/
theorem encodes_ref_encode (s : Bool) {c : ℕ} (k : ℤ) (hc : 0 < c) :
    Encodes s ((c : ℚ) * 10 ^ k) (ref_encode s c k) := by
  obtain ⟨h1, h2⟩ := strip_zeros_spec c k hc
  exact ⟨_, _, h1, h2.symm, rfl⟩

/-- A decimal has one encoding: d · 10^k with d % 10 ≠ 0 determines d and k. -/
theorem encodes_unique {s : Bool} {y : ℚ} {o o' : DtoaOut} (h : Encodes s y o)
    (h' : Encodes s y o') : o = o' := by
  obtain ⟨d, k, hd, hy, rfl⟩ := h
  obtain ⟨d', k', hd', hy', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := eq_of_mul_zpow_eq hd hd' (hy.symm.trans hy')
  rfl

theorem roundAt_nonneg {v : ℚ} (hv : 0 ≤ v) (k : ℤ) : 0 ≤ roundAt v k := by
  have := roundHalfEven_mono (div_nonneg hv (zpow_pos (by norm_num : (0 : ℚ) < 10) k).le)
  rwa [roundHalfEven_zero] at this

/-- At or below the place of the leading digit, v rounds to at least 1. -/
theorem roundAt_pos {v : ℚ} (hv : 0 < v) {k : ℤ} (hk : k ≤ Int.log 10 v) :
    0 < roundAt v k := by
  unfold roundAt
  have h0 : (10 : ℚ) ^ Int.log 10 v ≤ v := by
    exact_mod_cast Int.zpow_log_le_self (b := 10) (by norm_num) hv
  have h1 : (10 : ℚ) ^ k ≤ v := (zpow_le_zpow_right₀ (by norm_num) hk).trans h0
  have h2 : (1 : ℚ) ≤ v / 10 ^ k := by
    rw [le_div_iff₀ (zpow_pos (by norm_num) _)]; linarith
  have := le_roundHalfEven_of_lt (r := v / 10 ^ k) (n := 1) (by push_cast; linarith)
  omega

/-- From `big_place` up, every finite double rounds to 0: v < 2^1024 < 10^1100 / 2. -/
theorem roundAt_magnitude_eq_zero {b : ℕ} (hs : specialOut b = none) {k : ℤ}
    (hk : big_place ≤ k) : roundAt (magnitude b) k = 0 := by
  obtain ⟨hE, hm⟩ := finite_of_specialOut hs
  have hv0 := (magnitude_pos hm).le
  have hv : magnitude b < (2 : ℚ) ^ (1024 : ℤ) := by
    rw [zpow_ofNat]; exact magnitude_lt_two_pow_1024 hE
  -- 2 · 2^1024 = 2^1025 ≤ 10^1025 ≤ 10^k
  have h2 : (2 : ℚ) ^ (1024 + 1 : ℤ) = 2 ^ (1024 : ℤ) * 2 := zpow_add_one₀ two_ne_zero _
  have h210 : (2 : ℚ) ^ (1024 + 1 : ℤ) ≤ 10 ^ (1024 + 1 : ℤ) :=
    zpow_le_zpow_left₀ (by norm_num) (by norm_num) (by norm_num)
  have h10 : (10 : ℚ) ^ (1024 + 1 : ℤ) ≤ 10 ^ k :=
    zpow_le_zpow_right₀ (by norm_num) (le_trans (by norm_num [big_place]) hk)
  have hp : (0 : ℚ) < 10 ^ k := by positivity
  have hr0 : 0 ≤ magnitude b / 10 ^ k := by positivity
  have hr : magnitude b / 10 ^ k < 1 / 2 := by
    rw [div_lt_iff₀ hp]
    linarith
  have hfl : ⌊magnitude b / 10 ^ k⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hr0, by linarith⟩
  unfold roundAt roundHalfEven
  simp only [hfl, Int.cast_zero, sub_zero, hr, ↓reduceIte]

end SpecRef

/-! ## 3. Modes 2 and 3 -/

open SpecRef in
/-- **The mode 2 reference meets SPEC_02**, for every pattern and every ndigits. -/
theorem mode2_ref_spec (b : ℕ) (nd : ℤ) : Mode2Spec b nd (mode2_ref b nd) := by
  unfold Mode2Spec mode2_ref
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    obtain ⟨-, hm⟩ := finite_of_specialOut hs
    have hv := magnitude_pos hm
    simp only
    have hpos : 0 < roundAt (magnitude b) (sigPlace (magnitude b) (max 1 nd)) :=
      roundAt_pos hv (by unfold sigPlace; omega)
    have h := encodes_ref_encode (signBit b) (sigPlace (magnitude b) (max 1 nd))
      (c := (roundAt (magnitude b) (sigPlace (magnitude b) (max 1 nd))).toNat) (by omega)
    have e : (((roundAt (magnitude b) (sigPlace (magnitude b) (max 1 nd))).toNat : ℕ) : ℚ) =
        ((roundAt (magnitude b) (sigPlace (magnitude b) (max 1 nd)) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hpos.le
    rwa [e] at h

/-- **Mode 2's contract determines the output**: dtoa's output satisfies `Mode2Spec` exactly
when it equals the reference. -/
theorem mode2Spec_iff {b : ℕ} {nd : ℤ} {out : DtoaOut} :
    Mode2Spec b nd out ↔ out = mode2_ref b nd := by
  have h := mode2_ref_spec b nd
  constructor
  · intro h'
    unfold Mode2Spec at h h'
    cases hs : specialOut b with
    | some o => rw [hs] at h h'; rw [h', h]
    | none => rw [hs] at h h'; exact SpecRef.encodes_unique h' h
  · rintro rfl; exact h

open SpecRef in
/-- **The mode 3 reference meets SPEC_03 and SPEC_04**, for every pattern and every ndigits. -/
theorem mode3_ref_spec (b : ℕ) (nd : ℤ) : Mode3Spec b nd (mode3_ref b nd) := by
  unfold Mode3Spec mode3_ref
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    obtain ⟨-, hm⟩ := finite_of_specialOut hs
    have hv := magnitude_pos hm
    simp only
    have hc : (if big_place ≤ -clampNdigits nd then 0 else roundAt (magnitude b) (-clampNdigits nd))
        = roundAt (magnitude b) (-clampNdigits nd) := by
      split_ifs with h
      · exact (roundAt_magnitude_eq_zero hs h).symm
      · rfl
    rw [hc]
    split_ifs with h0
    · rfl
    · have hpos : 0 < roundAt (magnitude b) (-clampNdigits nd) :=
        lt_of_le_of_ne (roundAt_nonneg hv.le _) (Ne.symm h0)
      have h := encodes_ref_encode (signBit b) (-clampNdigits nd)
        (c := (roundAt (magnitude b) (-clampNdigits nd)).toNat) (by omega)
      have e : (((roundAt (magnitude b) (-clampNdigits nd)).toNat : ℕ) : ℚ) =
          ((roundAt (magnitude b) (-clampNdigits nd) : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos.le
      rwa [e] at h

/-- **Mode 3's contract determines the output**: dtoa's output satisfies `Mode3Spec` exactly
when it equals the reference. -/
theorem mode3Spec_iff {b : ℕ} {nd : ℤ} {out : DtoaOut} :
    Mode3Spec b nd out ↔ out = mode3_ref b nd := by
  have h := mode3_ref_spec b nd
  constructor
  · intro h'
    unfold Mode3Spec at h h'
    cases hs : specialOut b with
    | some o => rw [hs] at h h'; rw [h', h]
    | none =>
      rw [hs] at h h'
      simp only at h h'
      split_ifs at h h' with h0
      · rw [h', h]
      · exact SpecRef.encodes_unique h' h
  · rintro rfl; exact h

/-! ## 4. Mode 0: one step of the search

Fix v > 0, L ≥ 1 and k with 10^(k+L−1) ≤ v < 10^(k+L) (in the search, k = j + 1 − L with
j = Int.log 10 v), and a with a · 10^k ≤ v < (a + 1) · 10^k (in the search, a = ⌊v / 10^k⌋).
-/

namespace SpecRef

theorem ndigits_le_iff' (d L : ℕ) : ndigits d ≤ L ↔ d < 10 ^ L :=
  Nat.digits_length_le_iff (by norm_num) d

theorem lt_ndigits_iff' (d L : ℕ) : L < ndigits d ↔ 10 ^ L ≤ d :=
  Nat.lt_digits_length_iff (by norm_num) d

theorem ndigits_one : ndigits 1 = 1 := by decide

/-- 0 does not read back as a positive v. -/
theorem rnd64_zero_ne {v : ℚ} (hv : 0 < v) : rnd64 0 ≠ some v := by
  intro h
  have := (rnd64_eq_some_iff_val.1 h).1
  rw [rnd64Val_zero] at this
  linarith

/-- A decimal at a coarser place is an integer at place k. -/
theorem scale_up (d : ℕ) {k k' : ℤ} (h : k ≤ k') :
    (d : ℚ) * 10 ^ k' = ((d * 10 ^ (k' - k).toNat : ℕ) : ℚ) * 10 ^ k := by
  have hk : k' = k + ((k' - k).toNat : ℤ) := by omega
  conv_lhs => rw [hk]
  rw [zpow_add₀ (by norm_num), zpow_natCast]
  push_cast
  ring

/-- A decimal with at most L digits at a place finer than k is below 10^(k+L−1). -/
theorem lt_of_fine {d L : ℕ} {k k' : ℤ} (hd : d < 10 ^ L) (hk : k' < k) :
    (d : ℚ) * 10 ^ k' < 10 ^ (k + L - 1) := by
  have h1 : (d : ℚ) < 10 ^ L := by exact_mod_cast hd
  have h2 : (10 : ℚ) ^ k' ≤ 10 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e : (10 : ℚ) ^ (k + L - 1) = 10 ^ L * 10 ^ (k - 1) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  rw [e]
  calc (d : ℚ) * 10 ^ k' ≤ d * 10 ^ (k - 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ < 10 ^ L * 10 ^ (k - 1) := mul_lt_mul_of_pos_right h1 (zpow_pos (by norm_num) _)

section Step

variable {v : ℚ} {L : ℕ} {k : ℤ} {a : ℕ}

/-- Below v, nothing at place k or coarser is above a · 10^k. -/
theorem le_cand_of_coarse (ha2 : v < ((a : ℚ) + 1) * 10 ^ k) {d : ℕ} {k' : ℤ} (hk : k ≤ k')
    (h : (d : ℚ) * 10 ^ k' ≤ v) : (d : ℚ) * 10 ^ k' ≤ a * 10 ^ k := by
  have hp : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) k
  rw [scale_up d hk] at h ⊢
  set N := d * 10 ^ (k' - k).toNat
  have h1 : (N : ℚ) < a + 1 := lt_of_mul_lt_mul_right (h.trans_lt ha2) hp.le
  have h2 : N ≤ a := by
    have : N < a + 1 := by exact_mod_cast h1
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hp.le

/-- Above v, nothing at place k or coarser is below (a + 1) · 10^k. -/
theorem cand_le_of_coarse (ha1 : (a : ℚ) * 10 ^ k ≤ v) {d : ℕ} {k' : ℤ} (hk : k ≤ k')
    (h : v < (d : ℚ) * 10 ^ k') : ((a : ℚ) + 1) * 10 ^ k ≤ d * 10 ^ k' := by
  have hp : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) k
  rw [scale_up d hk] at h ⊢
  set N := d * 10 ^ (k' - k).toNat
  have h1 : (a : ℚ) < N := lt_of_mul_lt_mul_right (ha1.trans_lt h) hp.le
  have h2 : a + 1 ≤ N := by
    have : a < N := by exact_mod_cast h1
    omega
  have : ((a : ℚ) + 1) ≤ N := by exact_mod_cast h2
  exact mul_le_mul_of_nonneg_right this hp.le

/-- **The candidate below**: a decimal with at most L digits that is ≤ v is ≤ a · 10^k. -/
theorem le_cand (hL : 1 ≤ L) (hlo : (10 : ℚ) ^ (k + L - 1) ≤ v)
    (ha2 : v < ((a : ℚ) + 1) * 10 ^ k) {d : ℕ} {k' : ℤ} (hd : ndigits d ≤ L)
    (h : (d : ℚ) * 10 ^ k' ≤ v) : (d : ℚ) * 10 ^ k' ≤ a * 10 ^ k := by
  rcases le_or_gt k k' with hk | hk
  · exact le_cand_of_coarse ha2 hk h
  · have h1 := lt_of_fine ((ndigits_le_iff' d L).1 hd) hk
    have h2 := le_cand_of_coarse ha2 (d := 1) (k' := k + L - 1) (by omega)
      (by rw [Nat.cast_one, one_mul]; exact hlo)
    rw [Nat.cast_one, one_mul] at h2
    linarith

/-- **The candidate above**: a decimal with at most L digits that is > v is ≥ (a + 1) · 10^k. -/
theorem cand_le (hlo : (10 : ℚ) ^ (k + L - 1) ≤ v) (ha1 : (a : ℚ) * 10 ^ k ≤ v) {d : ℕ}
    {k' : ℤ} (hd : ndigits d ≤ L) (h : v < (d : ℚ) * 10 ^ k') :
    ((a : ℚ) + 1) * 10 ^ k ≤ d * 10 ^ k' := by
  rcases le_or_gt k k' with hk | hk
  · exact cand_le_of_coarse ha1 hk h
  · have h1 := lt_of_fine ((ndigits_le_iff' d L).1 hd) hk
    linarith

/-- **Completeness of the step**: if some decimal with at most L digits reads back as v, one of
the two candidates does, by convexity. -/
theorem cand_of_rt (hvv : rnd64 v = some v) (hL : 1 ≤ L) (hlo : (10 : ℚ) ^ (k + L - 1) ≤ v)
    (ha1 : (a : ℚ) * 10 ^ k ≤ v) (ha2 : v < ((a : ℚ) + 1) * 10 ^ k) {d : ℕ} {k' : ℤ}
    (hd : ndigits d ≤ L) (hrt : rnd64 ((d : ℚ) * 10 ^ k') = some v) :
    rnd64 ((a : ℚ) * 10 ^ k) = some v ∨ rnd64 (((a + 1 : ℕ) : ℚ) * 10 ^ k) = some v := by
  rcases le_or_gt ((d : ℚ) * 10 ^ k') v with h | h
  · left
    exact rnd64_convex (by positivity) (le_cand hL hlo ha2 hd h) ha1 hrt hvv
  · right
    push_cast
    exact rnd64_convex ((zpow_pos (by norm_num) _).le.trans hlo) ha2.le (cand_le hlo ha1 hd h)
      hvv hrt

/-- **One step gives `IsShortest`.** Suppose nothing with fewer than L digits reads back as v
(`hmin`), c is one of the two candidates, reads back, is the closer of the two that read back,
and is even on a tie. Then c · 10^k, trailing zeros stripped, is `IsShortest`.

The proof: every decimal with L digits that reads back is at or below a · 10^k, or at or above
(a + 1) · 10^k (`le_cand`, `cand_le`), and then that candidate reads back too (convexity). So
it is no closer than c, and on a tie it is the other candidate. At the first L, c has no
trailing zero (else c / 10 · 10^(k+1) would have read back with fewer digits), except c = 10 at
L = 1, where the tie with 9 · 10^k would put v at 9.5 · 10^k: `hnotie` rules that out. -/
theorem isShortest_of_choice (hvv : rnd64 v = some v) (hL : 1 ≤ L)
    (hlo : (10 : ℚ) ^ (k + L - 1) ≤ v)
    (ha1 : (a : ℚ) * 10 ^ k ≤ v) (ha2 : v < ((a : ℚ) + 1) * 10 ^ k) (haL : a + 1 ≤ 10 ^ L)
    (hmin : ∀ (d : ℕ) (k' : ℤ), rnd64 ((d : ℚ) * 10 ^ k') = some v → L ≤ ndigits d)
    (hnotie : rnd64 ((9 : ℚ) * 10 ^ k) = some v → rnd64 ((10 : ℚ) * 10 ^ k) = some v →
      2 * v = 19 * 10 ^ k → False)
    {c : ℕ} (hca : c = a ∨ c = a + 1) (hc : rnd64 ((c : ℚ) * 10 ^ k) = some v)
    (hclose : ∀ c' : ℕ, (c' = a ∨ c' = a + 1) → rnd64 ((c' : ℚ) * 10 ^ k) = some v →
      |(c : ℚ) * 10 ^ k - v| ≤ |(c' : ℚ) * 10 ^ k - v|)
    (htie : ∀ c' : ℕ, (c' = a ∨ c' = a + 1) → rnd64 ((c' : ℚ) * 10 ^ k) = some v → c' ≠ c →
      |(c' : ℚ) * 10 ^ k - v| = |(c : ℚ) * 10 ^ k - v| → c % 2 = 0) :
    IsShortest v (strip_zeros c k).1 (strip_zeros c k).2 := by
  have hp : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) k
  have hv0 : 0 < v := (zpow_pos (by norm_num) _).trans_le hlo
  have ha2' : v < ((a + 1 : ℕ) : ℚ) * 10 ^ k := by push_cast; exact ha2
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hc; exact absurd hc (rnd64_zero_ne hv0)
    · exact h
  obtain ⟨hd10, hdv⟩ := strip_zeros_spec c k hc0
  set d := (strip_zeros c k).1 with hd_def
  set k2 := (strip_zeros c k).2 with hk2_def
  have hcL : c ≤ 10 ^ L := by omega
  have hpowL : 10 ^ L = 10 * 10 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- At the first L, c has no trailing zero, except c = 10 at L = 1.
  have hcz : c % 10 ≠ 0 ∨ (L = 1 ∧ c = 10) := by
    by_contra hcon
    rw [not_or, not_not] at hcon
    obtain ⟨hc10, hne⟩ := hcon
    obtain ⟨c', rfl⟩ : ∃ c', c = 10 * c' := ⟨c / 10, by omega⟩
    have hrt' : rnd64 ((c' : ℚ) * 10 ^ (k + 1)) = some v := by
      rw [← hc, zpow_add_one₀ (by norm_num)]
      push_cast
      ring_nf
    have h1 := hmin c' (k + 1) hrt'
    have h2 : 10 ^ (L - 1) ≤ c' := (lt_ndigits_iff' c' (L - 1)).1 (by omega)
    have h4 : c' = 10 ^ (L - 1) := by omega
    have e : ((10 * c' : ℕ) : ℚ) * 10 ^ k = ((1 : ℕ) : ℚ) * 10 ^ (k + L) := by
      rw [h4, ← hpowL, zpow_add₀ (by norm_num), zpow_natCast]
      push_cast
      ring
    have hrt1 : rnd64 (((1 : ℕ) : ℚ) * 10 ^ (k + L)) = some v := by rw [← e]; exact hc
    have h5 := hmin 1 (k + L) hrt1
    rw [ndigits_one] at h5
    have hL1 : L = 1 := by omega
    subst hL1
    norm_num at h4
    exact hne ⟨rfl, by omega⟩
  -- d and k2
  have hdc : (d = c ∧ k2 = k) ∨ (L = 1 ∧ c = 10 ∧ d = 1 ∧ k2 = k + 1) := by
    rcases hcz with h | ⟨hL1, h10⟩
    · exact Or.inl (eq_of_mul_zpow_eq hd10 h hdv)
    · right
      have e : (d : ℚ) * 10 ^ k2 = ((1 : ℕ) : ℚ) * 10 ^ (k + 1) := by
        rw [hdv, h10, zpow_add_one₀ (by norm_num)]
        push_cast
        ring
      obtain ⟨h1, h2⟩ := eq_of_mul_zpow_eq hd10 (by norm_num) e
      exact ⟨hL1, h10, h1, h2⟩
  have hrtd : rnd64 ((d : ℚ) * 10 ^ k2) = some v := by rw [hdv]; exact hc
  have hdL : ndigits d = L := by
    have h1 := hmin d k2 hrtd
    rcases hdc with ⟨h, -⟩ | ⟨hL1, -, h, -⟩
    · rw [h] at h1 hd10 ⊢
      have h2 : c < 10 ^ L := by omega
      have := (ndigits_le_iff' c L).2 h2
      omega
    · rw [h, ndigits_one, hL1]
  have hy : (c : ℚ) * 10 ^ k = d * 10 ^ k2 := hdv.symm
  -- Every competitor with L digits is at or beyond one of the candidates, which reads back.
  have hcmp : ∀ (d' : ℕ) (k' : ℤ), rnd64 ((d' : ℚ) * 10 ^ k') = some v → ndigits d' = L →
      ((d' : ℚ) * 10 ^ k' ≤ v ∧ (d' : ℚ) * 10 ^ k' ≤ a * 10 ^ k ∧
        rnd64 ((a : ℚ) * 10 ^ k) = some v) ∨
      (v < (d' : ℚ) * 10 ^ k' ∧ ((a + 1 : ℕ) : ℚ) * 10 ^ k ≤ d' * 10 ^ k' ∧
        rnd64 (((a + 1 : ℕ) : ℚ) * 10 ^ k) = some v) := by
    intro d' k' hrt hn
    rcases le_or_gt ((d' : ℚ) * 10 ^ k') v with h | h
    · have h1 := le_cand hL hlo ha2 hn.le h
      exact Or.inl ⟨h, h1, rnd64_convex (by positivity) h1 ha1 hrt hvv⟩
    · have h1 := cand_le hlo ha1 hn.le h
      have h1' : ((a + 1 : ℕ) : ℚ) * 10 ^ k ≤ d' * 10 ^ k' := by push_cast; exact h1
      exact Or.inr ⟨h, h1', rnd64_convex hv0.le ha2'.le h1' hvv hrt⟩
  refine ⟨hd10, hrtd, fun d' k' h => hdL ▸ hmin d' k' h, ?_, ?_⟩
  · -- closest
    intro d' k' hrt hn
    rw [hdL] at hn
    rw [← hy]
    rcases hcmp d' k' hrt hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := hclose a (Or.inl rfl) h3
      rw [abs_of_nonpos (by linarith : (a : ℚ) * 10 ^ k - v ≤ 0)] at this
      rw [abs_of_nonpos (by linarith : (d' : ℚ) * 10 ^ k' - v ≤ 0)]
      linarith
    · have := hclose (a + 1) (Or.inr rfl) h3
      rw [abs_of_nonneg (by linarith : 0 ≤ ((a + 1 : ℕ) : ℚ) * 10 ^ k - v)] at this
      rw [abs_of_nonneg (by linarith : 0 ≤ (d' : ℚ) * 10 ^ k' - v)]
      linarith
  · -- tie_even
    intro d' k' hrt hn heq hne
    rw [hdL] at hn
    rw [← hy] at heq hne
    rcases hcmp d' k' hrt hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · -- below v: the competitor is a · 10^k, and c is the other candidate
      have hcl := hclose a (Or.inl rfl) h3
      rw [abs_of_nonpos (by linarith : (a : ℚ) * 10 ^ k - v ≤ 0)] at hcl
      rw [abs_of_nonpos (by linarith : (d' : ℚ) * 10 ^ k' - v ≤ 0)] at heq
      have hya : (d' : ℚ) * 10 ^ k' = a * 10 ^ k := by linarith
      have hac : a ≠ c := by rintro rfl; exact hne hya
      have hpar := htie a (Or.inl rfl) h3 hac
        (by rw [abs_of_nonpos (by linarith : (a : ℚ) * 10 ^ k - v ≤ 0)]; linarith)
      rcases hdc with ⟨h, -⟩ | ⟨hL1, h10, h, -⟩
      · rw [h]; exact hpar
      · exfalso
        have ha9 : a = 9 := by omega
        have hcv : v ≤ (c : ℚ) * 10 ^ k := by
          rcases hca with e | e
          · exact absurd e.symm hac
          · rw [e]; exact ha2'.le
        rw [abs_of_nonneg (by linarith : 0 ≤ (c : ℚ) * 10 ^ k - v)] at heq
        rw [ha9] at hya h3
        rw [h10] at heq hc
        push_cast at hya h3 heq hc
        exact hnotie h3 hc (by linarith)
    · -- above v: the competitor is (a + 1) · 10^k, and c = a
      have hcl := hclose (a + 1) (Or.inr rfl) h3
      rw [abs_of_nonneg (by linarith : 0 ≤ ((a + 1 : ℕ) : ℚ) * 10 ^ k - v)] at hcl
      rw [abs_of_nonneg (by linarith : 0 ≤ (d' : ℚ) * 10 ^ k' - v)] at heq
      have hyb : (d' : ℚ) * 10 ^ k' = ((a + 1 : ℕ) : ℚ) * 10 ^ k := by linarith
      have hac : a + 1 ≠ c := by rintro rfl; exact hne hyb
      have hpar := htie (a + 1) (Or.inr rfl) h3 hac
        (by rw [abs_of_nonneg (by linarith : 0 ≤ ((a + 1 : ℕ) : ℚ) * 10 ^ k - v)]; linarith)
      rcases hdc with ⟨h, -⟩ | ⟨hL1, h10, h, -⟩
      · rw [h]; exact hpar
      · exfalso
        subst hL1
        norm_num at haL
        omega

end Step

/-! ## 5. Mode 0: the step on a double, 17 digits, and the search -/

/-- The bounds the step needs, at k = j + 1 − L and a = ⌊v / 10^k⌋. -/
theorem step_bounds {v : ℚ} (hv : 0 < v) {L : ℕ} {k : ℤ} (hk : k = Int.log 10 v + 1 - L) :
    (10 : ℚ) ^ (k + L - 1) ≤ v ∧ v < 10 ^ (k + L) ∧
      ((⌊v / 10 ^ k⌋.toNat : ℕ) : ℚ) * 10 ^ k ≤ v ∧
      v < (((⌊v / 10 ^ k⌋.toNat : ℕ) : ℚ) + 1) * 10 ^ k ∧
      ⌊v / 10 ^ k⌋.toNat + 1 ≤ 10 ^ L := by
  have hp : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) k
  have e1 : k + L - 1 = Int.log 10 v := by omega
  have e2 : k + L = Int.log 10 v + 1 := by omega
  have hlo : (10 : ℚ) ^ (k + L - 1) ≤ v := by
    rw [e1]; exact_mod_cast Int.zpow_log_le_self (b := 10) (by norm_num) hv
  have hhi : v < (10 : ℚ) ^ (k + L) := by
    rw [e2]; exact_mod_cast Int.lt_zpow_succ_log_self (b := 10) (by norm_num) v
  have h0 : 0 ≤ ⌊v / 10 ^ k⌋ := Int.floor_nonneg.2 (div_nonneg hv.le hp.le)
  have hc : ((⌊v / 10 ^ k⌋.toNat : ℕ) : ℚ) = ((⌊v / 10 ^ k⌋ : ℤ) : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  have ha1 : ((⌊v / 10 ^ k⌋.toNat : ℕ) : ℚ) * 10 ^ k ≤ v := by
    rw [hc, ← le_div_iff₀ hp]; exact Int.floor_le _
  have ha2 : v < (((⌊v / 10 ^ k⌋.toNat : ℕ) : ℚ) + 1) * 10 ^ k := by
    rw [hc, ← div_lt_iff₀ hp]; exact Int.lt_floor_add_one _
  refine ⟨hlo, hhi, ha1, ha2, ?_⟩
  have e3 : (10 : ℚ) ^ (k + L) = ((10 ^ L : ℕ) : ℚ) * 10 ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  have h3 : ((⌊v / 10 ^ k⌋.toNat : ℕ) : ℚ) < ((10 ^ L : ℕ) : ℚ) :=
    lt_of_mul_lt_mul_right (ha1.trans_lt (hhi.trans_eq e3)) hp.le
  have : ⌊v / 10 ^ k⌋.toNat < 10 ^ L := by exact_mod_cast h3
  omega

/-- 2 · m · 2^(−e) is never 19 · 10^(−n−1): times 2^e · 10^(n+1), 5 divides the left side
only. -/
theorem no_dyadic_tie (m n e : ℕ)
    (h : 2 * ((m : ℚ) * 2 ^ (-(e : ℤ))) = 19 * 10 ^ (-((n + 1 : ℕ) : ℤ))) : False := by
  have hA : (2 : ℚ) ^ (-(e : ℤ)) * 2 ^ e = 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hB : (10 : ℚ) ^ (-((n + 1 : ℕ) : ℤ)) * 10 ^ (n + 1) = 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hq : (2 : ℚ) * m * 10 ^ (n + 1) = 19 * 2 ^ e := by
    linear_combination ((10 : ℚ) ^ (n + 1) * 2 ^ e) * h - 2 * (m : ℚ) * 10 ^ (n + 1) * hA
      + 19 * (2 : ℚ) ^ e * hB
  have hN : 2 * m * 10 ^ (n + 1) = 19 * 2 ^ e := by exact_mod_cast hq
  have h5 : 5 ∣ 19 * 2 ^ e := by
    rw [← hN]; exact Dvd.dvd.mul_left (dvd_pow (by norm_num) (by omega)) _
  rcases (Nat.Prime.dvd_mul (by norm_num)).1 h5 with h | h
  · norm_num at h
  · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h
    norm_num at this

/-- The tie that `isShortest_of_choice` must rule out: no double is 9.5 · 10^k with both
9 · 10^k and 10 · 10^k reading back. The round trip interval would be at least 10^k wide, so
2^(expo b) ≥ 10^k and mant b ≤ 9: a subnormal below 1, with k < 0. Then
2 · mant · 10^(−k) = 19 · 2^1074, and 5 divides the left side only. -/
theorem no_tie {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) {k : ℤ}
    (h9 : rnd64 ((9 : ℚ) * 10 ^ k) = some (magnitude b))
    (h10 : rnd64 ((10 : ℚ) * 10 ^ k) = some (magnitude b))
    (hv : 2 * magnitude b = 19 * 10 ^ k) : False := by
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  have b9 := ((rnd64_eq_some_iff hE hm _).1 h9).bounds
  have b10 := ((rnd64_eq_some_iff hE hm _).1 h10).bounds
  have hw := upperMid_sub_lowerMid_le b
  have hk : (10 : ℚ) ^ k ≤ 2 ^ expo b := by linarith [b9.1, b10.2]
  have hmv : magnitude b = mant b * 2 ^ expo b := rfl
  have hm19 : (2 * mant b : ℚ) ≤ 19 := by
    have : (2 * mant b : ℚ) * 2 ^ expo b ≤ 19 * 2 ^ expo b := by
      rw [mul_assoc, ← hmv, hv]; linarith
    exact le_of_mul_le_mul_right this hu
  have hm9 : mant b ≤ 9 := by
    have : 2 * mant b ≤ 19 := by exact_mod_cast hm19
    omega
  have hE0 : expField b = 0 := by
    by_contra h
    have := two_pow_le_mant h
    omega
  have he : expo b = -1074 := by unfold expo; rw [ite_eq_left hE0]
  have hk0 : k < 0 := by
    by_contra h
    have h1 : (1 : ℚ) ≤ 10 ^ k := one_le_zpow₀ (by norm_num) (not_lt.1 h)
    have h2 : (2 : ℚ) ^ (-1074 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
    rw [he] at hk
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
  rw [hmv, he, hn] at hv
  exact no_dyadic_tie (mant b) n 1074 (by rw [Nat.cast_ofNat]; exact hv)

theorem inRoundTrip_of_lt {b : ℕ} {y : ℚ} (h1 : lowerMid b < y) (h2 : y < upperMid b) :
    InRoundTrip b y := by
  unfold InRoundTrip
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- **17 digits suffice**: at L = 17 one of the two candidates reads back. The step 10^k,
k = j − 16, is at most v / 10^16 < 2^53 · 2^(expo b) / 10^16, narrower than the round trip
interval (2^(expo b) wide, or ¾ of that at a skewed power of two, where v = 2^52 · 2^(expo b)).
So a · 10^k is above the lower midpoint, or (a + 1) · 10^k is below the upper one. -/
theorem rt_seventeen {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) {k : ℤ}
    (hk : k = Int.log 10 (magnitude b) + 1 - (17 : ℕ)) :
    rnd64 (((⌊magnitude b / 10 ^ k⌋.toNat : ℕ) : ℚ) * 10 ^ k) = some (magnitude b) ∨
      rnd64 (((⌊magnitude b / 10 ^ k⌋.toNat + 1 : ℕ) : ℚ) * 10 ^ k) = some (magnitude b) := by
  have hv := magnitude_pos hm
  obtain ⟨hlo, -, ha1, ha2, -⟩ := step_bounds hv hk
  set a := ⌊magnitude b / 10 ^ k⌋.toNat
  have hp : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) k
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  have e16 : (10 : ℚ) ^ (k + ((17 : ℕ) : ℤ) - 1) = 10 ^ k * 10 ^ (16 : ℕ) := by
    rw [show k + ((17 : ℕ) : ℤ) - 1 = k + ((16 : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_natCast]
  rw [e16] at hlo
  have hmv : magnitude b = mant b * 2 ^ expo b := rfl
  have hup : upperMid b = ((mant b : ℚ) + 1 / 2) * 2 ^ expo b := rfl
  have hw : (10 : ℚ) ^ k < upperMid b - lowerMid b := by
    by_cases hs : isSkewed b = true
    · rw [lowerMid_of_isSkewed hs, hup, mant_of_isSkewed hs]
      rw [hmv, mant_of_isSkewed hs] at hlo
      push_cast at hlo ⊢
      nlinarith
    · rw [lowerMid_of_not_isSkewed hs, hup]
      have hm53 : (mant b : ℚ) < 2 ^ 53 := by exact_mod_cast mant_lt b
      rw [hmv] at hlo
      nlinarith
  have hlm := lowerMid_lt_magnitude b
  have hum := magnitude_lt_upperMid b
  by_cases hlow : lowerMid b < a * 10 ^ k
  · left
    exact (rnd64_eq_some_iff hE hm _).2 (inRoundTrip_of_lt hlow (by linarith))
  · right
    push_cast
    exact (rnd64_eq_some_iff hE hm _).2 (inRoundTrip_of_lt (by linarith) (by linarith))

/-- When one step returns nothing, neither candidate reads back. -/
theorem mode0_try_none {v : ℚ} {s : Bool} {L : ℕ} {k : ℤ} {a : ℕ}
    (hk : k = Int.log 10 v + 1 - L) (ha : a = ⌊v / 10 ^ k⌋.toNat)
    (h : mode0_try v s L = none) :
    rnd64 ((a : ℚ) * 10 ^ k) ≠ some v ∧ rnd64 (((a + 1 : ℕ) : ℚ) * 10 ^ k) ≠ some v := by
  unfold mode0_try at h
  simp only at h
  rw [← hk, ← ha] at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i h1 h2
    exact ⟨beq_eq_false_iff_ne.1 h1, beq_eq_false_iff_ne.1 h2⟩

/-- When one step returns o, o is c · 10^k for a candidate c that reads back, is the closer of
the two candidates that read back, and is even on a tie. -/
theorem mode0_try_some {v : ℚ} (hv : 0 < v) {s : Bool} {L : ℕ} {k : ℤ} {a : ℕ}
    (hk : k = Int.log 10 v + 1 - L) (ha : a = ⌊v / 10 ^ k⌋.toNat) {o : DtoaOut}
    (h : mode0_try v s L = some o) :
    ∃ c : ℕ, o = ref_encode s c k ∧ (c = a ∨ c = a + 1) ∧ rnd64 ((c : ℚ) * 10 ^ k) = some v ∧
      (∀ c' : ℕ, (c' = a ∨ c' = a + 1) → rnd64 ((c' : ℚ) * 10 ^ k) = some v →
        |(c : ℚ) * 10 ^ k - v| ≤ |(c' : ℚ) * 10 ^ k - v|) ∧
      (∀ c' : ℕ, (c' = a ∨ c' = a + 1) → rnd64 ((c' : ℚ) * 10 ^ k) = some v → c' ≠ c →
        |(c' : ℚ) * 10 ^ k - v| = |(c : ℚ) * 10 ^ k - v| → c % 2 = 0) := by
  obtain ⟨-, -, ha1, ha2, -⟩ := step_bounds hv hk
  rw [← ha] at ha1 ha2
  have eb : |(a : ℚ) * 10 ^ k - v| = v - a * 10 ^ k := by
    rw [abs_of_nonpos (by linarith)]; ring
  have ea : |((a + 1 : ℕ) : ℚ) * 10 ^ k - v| = (a + 1) * 10 ^ k - v := by
    rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
  unfold mode0_try at h
  simp only at h
  rw [← hk, ← ha] at h
  split at h
  · -- both read back: the closer one, the even one on a tie
    rename_i h1 h2
    have h1 := beq_iff_eq.1 h1
    have h2 := beq_iff_eq.1 h2
    simp only [Option.some.injEq] at h
    by_cases hlt : v - a * 10 ^ k < (a + 1) * 10 ^ k - v
    · rw [ite_eq_left hlt] at h
      refine ⟨a, h.symm, Or.inl rfl, h1, ?_, ?_⟩
      · rintro c' (rfl | rfl) -
        · exact le_rfl
        · rw [eb, ea]; exact hlt.le
      · rintro c' (rfl | rfl) - hne heq
        · exact absurd rfl hne
        · rw [eb, ea] at heq; linarith
    · rw [ite_eq_right hlt] at h
      by_cases hgt : (a + 1) * 10 ^ k - v < v - a * 10 ^ k
      · rw [ite_eq_left hgt] at h
        refine ⟨a + 1, h.symm, Or.inr rfl, h2, ?_, ?_⟩
        · rintro c' (rfl | rfl) -
          · rw [eb, ea]; exact hgt.le
          · exact le_rfl
        · rintro c' (rfl | rfl) - hne heq
          · rw [eb, ea] at heq; linarith
          · exact absurd rfl hne
      · rw [ite_eq_right hgt] at h
        have hclose : ∀ c : ℕ, (c = a ∨ c = a + 1) → ∀ c' : ℕ, (c' = a ∨ c' = a + 1) →
            |(c : ℚ) * 10 ^ k - v| ≤ |(c' : ℚ) * 10 ^ k - v| := by
          rintro c (rfl | rfl) c' (rfl | rfl) <;> simp only [eb, ea] <;> linarith
        by_cases hpar : a % 2 = 0
        · rw [ite_eq_left hpar] at h
          exact ⟨a, h.symm, Or.inl rfl, h1, fun c' hc' _ => hclose a (Or.inl rfl) c' hc',
            fun _ _ _ _ _ => hpar⟩
        · rw [ite_eq_right hpar] at h
          exact ⟨a + 1, h.symm, Or.inr rfl, h2, fun c' hc' _ => hclose (a + 1) (Or.inr rfl) c' hc',
            fun _ _ _ _ _ => by omega⟩
  · -- only a · 10^k reads back
    rename_i h1 h2
    have h1 := beq_iff_eq.1 h1
    have h2 := beq_eq_false_iff_ne.1 h2
    simp only [Option.some.injEq] at h
    refine ⟨a, h.symm, Or.inl rfl, h1, ?_, ?_⟩
    · rintro c' (rfl | rfl) hrt
      · exact le_rfl
      · exact absurd hrt h2
    · rintro c' (rfl | rfl) hrt hne
      · exact absurd rfl hne
      · exact absurd hrt h2
  · -- only (a + 1) · 10^k reads back
    rename_i h1 h2
    have h1 := beq_eq_false_iff_ne.1 h1
    have h2 := beq_iff_eq.1 h2
    simp only [Option.some.injEq] at h
    refine ⟨a + 1, h.symm, Or.inr rfl, h2, ?_, ?_⟩
    · rintro c' (rfl | rfl) hrt
      · exact absurd hrt h1
      · exact le_rfl
    · rintro c' (rfl | rfl) hrt hne
      · exact absurd hrt h1
      · exact absurd rfl hne
  · cases h

/-- The search returns the first L where the step returns something. -/
theorem mode0_search_some {v : ℚ} {s : Bool} : ∀ (fuel L : ℕ) {o : DtoaOut} {L' : ℕ},
    mode0_search v s fuel L = some (o, L') →
      L ≤ L' ∧ mode0_try v s L' = some o ∧
        ∀ L'', L ≤ L'' → L'' < L' → mode0_try v s L'' = none
  | 0, L, o, L', h => by simp [mode0_search] at h
  | fuel + 1, L, o, L', h => by
    unfold mode0_search at h
    cases ht : mode0_try v s L with
    | some o' =>
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, ht, fun L'' h1 h2 => absurd h2 (by omega)⟩
    | none =>
      simp only [ht] at h
      obtain ⟨h1, h2, h3⟩ := mode0_search_some fuel (L + 1) h
      refine ⟨by omega, h2, fun L'' hl1 hl2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hl1 with rfl | hl
      · exact ht
      · exact h3 L'' hl hl2

/-- The search returns something if the step does at some L within its fuel. -/
theorem mode0_search_ne_none {v : ℚ} {s : Bool} : ∀ (fuel L L0 : ℕ), L ≤ L0 → L0 < L + fuel →
    mode0_try v s L0 ≠ none → mode0_search v s fuel L ≠ none
  | 0, L, L0, h1, h2, _ => by omega
  | fuel + 1, L, L0, h1, h2, h0 => by
    unfold mode0_search
    cases ht : mode0_try v s L with
    | some o' => simp
    | none =>
      simp only
      have : L ≠ L0 := by rintro rfl; exact h0 ht
      exact mode0_search_ne_none fuel (L + 1) L0 (by omega) (by omega) h0

/-- **The mode 0 search on a positive finite double**: it stops at some L ≤ 17, and what it
returns is `IsShortest`. -/
theorem mode0_search_spec {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    ∃ (o : DtoaOut) (L : ℕ), mode0_search (magnitude b) (signBit b) 20 1 = some (o, L) ∧
      L ≤ 17 ∧ ∃ (d : ℕ) (k : ℤ), IsShortest (magnitude b) d k ∧
        o = ⟨digitString d, k + ndigits d, signBit b⟩ := by
  have hv := magnitude_pos hm
  have hvv := rnd64_magnitude hE hm
  -- the search finds something, since L = 17 works
  have h17 : mode0_try (magnitude b) (signBit b) 17 ≠ none := by
    intro h
    have := mode0_try_none rfl rfl h
    rcases rt_seventeen hE hm rfl with h' | h'
    · exact this.1 h'
    · exact this.2 h'
  have hne := mode0_search_ne_none 20 1 17 (by norm_num) (by norm_num) h17
  obtain ⟨⟨o, L⟩, hr⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨hL, ho, hfirst⟩ := mode0_search_some 20 1 hr
  have hL17 : L ≤ 17 := by
    by_contra h
    exact h17 (hfirst 17 (by norm_num) (by omega))
  refine ⟨o, L, hr, hL17, ?_⟩
  -- nothing with fewer than L digits reads back: the search stopped at the first L
  have hmin : ∀ (d : ℕ) (k' : ℤ), rnd64 ((d : ℚ) * 10 ^ k') = some (magnitude b) →
      L ≤ ndigits d := by
    intro d k' hrt
    by_contra hlt
    rcases Nat.eq_zero_or_pos (ndigits d) with h0 | h0
    · have hd0 : d = 0 := by
        have := (ndigits_le_iff' d 0).1 (by omega)
        omega
      rw [hd0, Nat.cast_zero, zero_mul] at hrt
      exact rnd64_zero_ne hv hrt
    · have hn := hfirst (ndigits d) h0 (by omega)
      obtain ⟨hlo, -, ha1, ha2, -⟩ := step_bounds hv (L := ndigits d) rfl
      have := mode0_try_none rfl rfl hn
      rcases cand_of_rt hvv h0 hlo ha1 ha2 le_rfl hrt with h' | h'
      · exact this.1 h'
      · exact this.2 h'
  obtain ⟨hlo, -, ha1, ha2, haL⟩ := step_bounds hv (L := L) rfl
  obtain ⟨c, rfl, hca, hc, hclose, htie⟩ := mode0_try_some hv rfl rfl ho
  exact ⟨_, _, isShortest_of_choice hvv hL hlo ha1 ha2 haL hmin
    (fun h9 h10 h19 => no_tie hE hm h9 h10 h19) hca hc hclose htie, rfl⟩

end SpecRef

/-! ## 6. Mode 0 -/

open SpecRef in
/-- **The mode 0 reference meets SPEC_01**, for every pattern, with no hypothesis: its search
always stops by 17 digits (`mode0_ref_at_le`), with the shortest decimal that reads back, the
closest of those, ties to even. -/
theorem mode0_ref_spec (b : ℕ) : Mode0Spec b (mode0_ref b) := by
  unfold Mode0Spec mode0_ref mode0_ref_at
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    obtain ⟨hE, hm⟩ := finite_of_specialOut hs
    obtain ⟨o, L, hr, -, d, k, hd, ho⟩ := mode0_search_spec hE hm
    simp only [hr]
    exact ⟨d, k, hd, ho⟩

open SpecRef in
/-- The mode 0 search stops at L ≤ 17 for every pattern (0 for the special values). -/
theorem mode0_ref_at_le (b : ℕ) : (mode0_ref_at b).2 ≤ 17 := by
  unfold mode0_ref_at
  cases hs : specialOut b with
  | some o => simp
  | none =>
    obtain ⟨hE, hm⟩ := finite_of_specialOut hs
    obtain ⟨o, L, hr, hL, -⟩ := mode0_search_spec hE hm
    simp only [hr]
    exact hL

/-- **Mode 0's contract determines the output**: dtoa's output satisfies `Mode0Spec` exactly
when it equals the reference (`isShortest_unique`). -/
theorem mode0Spec_iff {b : ℕ} {out : DtoaOut} : Mode0Spec b out ↔ out = mode0_ref b := by
  have h := mode0_ref_spec b
  constructor
  · intro h'
    unfold Mode0Spec at h h'
    cases hs : specialOut b with
    | some o => rw [hs] at h h'; rw [h', h]
    | none =>
      rw [hs] at h h'
      obtain ⟨d, k, hd, rfl⟩ := h'
      obtain ⟨d', k', hd', e⟩ := h
      obtain ⟨rfl, rfl⟩ := isShortest_unique hd hd'
      exact e.symm
  · rintro rfl; exact h

/-! ## 7. The statements are decidable

By the three `iff`s, comparing with the reference decides each statement. -/

instance (b : ℕ) (out : DtoaOut) : Decidable (Mode0Spec b out) :=
  decidable_of_iff _ mode0Spec_iff.symm

instance (b : ℕ) (nd : ℤ) (out : DtoaOut) : Decidable (Mode2Spec b nd out) :=
  decidable_of_iff _ mode2Spec_iff.symm

instance (b : ℕ) (nd : ℤ) (out : DtoaOut) : Decidable (Mode3Spec b nd out) :=
  decidable_of_iff _ mode3Spec_iff.symm

end Uscale
