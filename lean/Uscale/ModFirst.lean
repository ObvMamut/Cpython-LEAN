/-
modfirst: the least x ≥ 0 with a · x mod m in [lo, hi] (docs/PROOF.md#large-powers).

Cox ("Fast Unrounded Scaling: Proof by Ivy", section "Modular Search") writes modfirst as an
imperative loop. It is only used inside the proof, never in the C, so here it is the same
search written as a recursion that is easier to prove correct. With c = a mod m and
1 ≤ lo ≤ hi < m, each step does one of three things:
* **Reflect.** If c > m/2, solve for m − c and the mirrored interval [m − hi, m − lo]. The hits
  are the same, because (m − c) · x ≡ −(c · x) (mod m).
* **Answer directly.** If some multiple of c lies in [lo, hi], the answer is ⌈lo / c⌉.
* **Recurse.** Otherwise [lo, hi] lies strictly between two multiples of c. A hit x with
  c · x = m · y + r and r ∈ [lo, hi] matches exactly one y with (−m) · y mod c in
  [lo mod c, hi mod c], and then x = ⌈(m · y + lo) / c⌉. That map is monotone, so the least y
  gives the least x. The modulus drops from m to c ≤ m / 2.

Termination is by fuel: `none` means the fuel ran out and nothing is claimed. The modulus at
least halves every two steps, so 2 · log₂ m + 2 steps always suffice, but that bound is not
proven, because nothing depends on it. A computation that does finish is covered by
`modfirst_correct`.
-/
import Mathlib

namespace Uscale

/-- x is a hit when a · x mod m lies in [lo, hi]. -/
def Hit (a m lo hi x : ℕ) : Prop := lo ≤ a * x % m ∧ a * x % m ≤ hi

/-- What modfirst promises: `some x` is the least hit, and `none` means there is no hit. -/
def FirstHit (a m lo hi : ℕ) : Option ℕ → Prop
  | some x => Hit a m lo hi x ∧ ∀ y, Hit a m lo hi y → x ≤ y
  | none => ∀ y, ¬ Hit a m lo hi y

/-- (−m) mod c, as a natural number. -/
def negMod (m c : ℕ) : ℕ := if m % c = 0 then 0 else c - m % c

/-- modfirst fuel a m lo hi: `some (some x)` with x the least x ≥ 0 such that a · x mod m lies
in [lo, hi]; `some none` if there is no such x; `none` if the fuel ran out or hi ≥ m. -/
def modfirst : ℕ → ℕ → ℕ → ℕ → ℕ → Option (Option ℕ)
  | 0, _, _, _, _ => none
  | fuel + 1, a, m, lo, hi =>
    if lo = 0 then some (some 0)
    else if hi < lo then some none
    else if m ≤ hi then none
    else if a % m = 0 then some none
    else if m < 2 * (a % m) then modfirst fuel (m - a % m) m (m - hi) (m - lo)
    else if a % m * ((lo + a % m - 1) / (a % m)) ≤ hi then
      some (some ((lo + a % m - 1) / (a % m)))
    else
      (modfirst fuel (negMod m (a % m)) (a % m) (lo % (a % m)) (hi % (a % m))).map
        (Option.map fun y => (m * y + lo + a % m - 1) / (a % m))

/-! ### Small facts about naturals -/

/-- (v + c − 1) / c = x when v ≤ c · x < v + c. -/
theorem ceil_div_eq {c v x : ℕ} (h1 : v ≤ c * x) (h2 : c * x < v + c) :
    (v + c - 1) / c = x := by
  have hxc : x * c = c * x := Nat.mul_comm _ _
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

/-- (lo + c − 1) / c is the least k with lo ≤ c · k. -/
theorem ceil_div_spec {c lo : ℕ} (hc : 0 < c) :
    lo ≤ c * ((lo + c - 1) / c) ∧ ∀ y, lo ≤ c * y → (lo + c - 1) / c ≤ y := by
  constructor
  · have h := Nat.lt_div_mul_add (a := lo + c - 1) hc
    have hcomm : (lo + c - 1) / c * c = c * ((lo + c - 1) / c) := Nat.mul_comm _ _
    omega
  · intro y hy
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hc, Nat.succ_mul]
    have hcomm : y * c = c * y := Nat.mul_comm _ _
    omega

/-- v mod c = v − c · j when c · j ≤ v < c · j + c. -/
theorem mod_of_mem {c j v : ℕ} (h1 : c * j ≤ v) (h2 : v < c * j + c) : v % c = v - c * j := by
  have hdiv : v / c = j := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; exact h1
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact h2
  have := Nat.mod_add_div v c
  rw [hdiv] at this
  omega

/-- c divides (−m) mod c + m. -/
theorem dvd_negMod_add {c : ℕ} (m : ℕ) (hc : 0 < c) : c ∣ negMod m c + m := by
  unfold negMod
  split_ifs with h
  · rw [Nat.zero_add]; exact Nat.dvd_of_mod_eq_zero h
  · have h1 := Nat.mod_add_div m c
    have h2 : m % c < c := Nat.mod_lt _ hc
    exact ⟨1 + m / c, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-! ### Each step preserves the set of hits -/

theorem firstHit_congr {a m lo hi a' m' lo' hi' : ℕ} (r : Option ℕ)
    (h : ∀ x, Hit a m lo hi x ↔ Hit a' m' lo' hi' x) :
    FirstHit a m lo hi r ↔ FirstHit a' m' lo' hi' r := by
  cases r with
  | none => simp only [FirstHit, h]
  | some x => simp only [FirstHit, h]

theorem hit_mod (a m lo hi x : ℕ) : Hit (a % m) m lo hi x ↔ Hit a m lo hi x := by
  simp only [Hit, Nat.mod_mul_mod]

/-- Reflection: (m − c) · x mod m = m − (c · x mod m) whenever the latter is nonzero. -/
theorem hit_reflect {c m lo hi x : ℕ} (hcm : c < m) (hlo : 1 ≤ lo) (hhi : hi < m) :
    Hit (m - c) m (m - hi) (m - lo) x ↔ Hit c m lo hi x := by
  have hm : 0 < m := by omega
  have hr : c * x % m < m := Nat.mod_lt _ hm
  have hs : (m - c) * x % m < m := Nat.mod_lt _ hm
  have hsum : ((m - c) * x % m + c * x % m) % m = 0 := by
    rw [← Nat.add_mod, ← Nat.add_mul, Nat.sub_add_cancel hcm.le, Nat.mul_mod_right]
  -- So the two residues sum to 0 or to m.
  have h01 : (m - c) * x % m + c * x % m = 0 ∨ (m - c) * x % m + c * x % m = m := by
    have hd := Nat.div_add_mod ((m - c) * x % m + c * x % m) m
    have hq : ((m - c) * x % m + c * x % m) / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]; omega
    rw [hsum, Nat.add_zero] at hd
    generalize ((m - c) * x % m + c * x % m) / m = q at hd hq
    rcases (show q = 0 ∨ q = 1 by omega) with hq0 | hq1
    · left; rw [hq0, Nat.mul_zero] at hd; omega
    · right; rw [hq1, Nat.mul_one] at hd; omega
  unfold Hit
  omega

/-! ### The three kinds of step -/

theorem firstHit_zero (a m hi : ℕ) : FirstHit a m 0 hi (some 0) :=
  ⟨⟨Nat.zero_le _, by simp⟩, fun y _ => Nat.zero_le y⟩

theorem firstHit_empty {a m lo hi : ℕ} (h : hi < lo) : FirstHit a m lo hi none :=
  fun _ hy => by unfold Hit at hy; omega

theorem firstHit_mod_zero {a m lo hi : ℕ} (hlo : 1 ≤ lo) (hc : a % m = 0) :
    FirstHit a m lo hi none := by
  intro y hy
  rw [← hit_mod, hc] at hy
  unfold Hit at hy
  simp at hy
  omega

/-- If a multiple of c lies in [lo, hi], the least hit is ⌈lo / c⌉. -/
theorem firstHit_direct {c m lo hi : ℕ} (hc : 0 < c) (hhi : hi < m)
    (hk : c * ((lo + c - 1) / c) ≤ hi) : FirstHit c m lo hi (some ((lo + c - 1) / c)) := by
  obtain ⟨h1, h2⟩ := ceil_div_spec (lo := lo) hc
  refine ⟨?_, ?_⟩
  · unfold Hit
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro y hy
    apply h2
    unfold Hit at hy
    by_contra hcy
    rw [Nat.mod_eq_of_lt (by omega)] at hy
    omega

/-- When no multiple of c lies in [lo, hi], the interval sits strictly between c · j and
c · j + c. -/
theorem gap_structure {c lo hi : ℕ} (hc : 0 < c) (hle : lo ≤ hi)
    (hk : hi < c * ((lo + c - 1) / c)) :
    ∃ j, c * j < lo ∧ hi < c * j + c ∧ lo % c = lo - c * j ∧ hi % c = hi - c * j := by
  obtain ⟨h1, h2⟩ := ceil_div_spec (lo := lo) hc
  set K := (lo + c - 1) / c with hK
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have hj : c * (K - 1) < lo := by
    by_contra hcon
    have := h2 (K - 1) (by omega)
    omega
  have hcK : c * K = c * (K - 1) + c := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨K - 1, hj, by omega, mod_of_mem (by omega) (by omega),
    mod_of_mem (by omega) (by omega)⟩

/-- Euclid step, forwards: a hit x gives a hit y = c · x / m of the smaller problem, and
x = ⌈(m · y + lo) / c⌉. -/
theorem euclid_forward {c m lo hi x : ℕ} (hc : 0 < c) (hle : lo ≤ hi)
    (hk : hi < c * ((lo + c - 1) / c)) (hx : Hit c m lo hi x) :
    Hit (negMod m c) c (lo % c) (hi % c) (c * x / m) ∧
      x = (m * (c * x / m) + lo + c - 1) / c := by
  obtain ⟨j, hj1, hj2, hjlo, hjhi⟩ := gap_structure hc hle hk
  unfold Hit at hx
  have hd := Nat.div_add_mod (c * x) m
  -- negMod · y ≡ r (mod c), where c · x = m · y + r.
  have hA : negMod m c * (c * x / m) ≡ c * x % m [MOD c] := by
    have h1 : negMod m c * (c * x / m) + m * (c * x / m) ≡ 0 [MOD c] := by
      rw [Nat.modEq_zero_iff_dvd, ← Nat.add_mul]
      exact Dvd.dvd.mul_right (dvd_negMod_add m hc) _
    have h2 : c * x % m + m * (c * x / m) ≡ 0 [MOD c] := by
      rw [Nat.modEq_zero_iff_dvd, Nat.add_comm, hd]
      exact Dvd.intro x rfl
    exact Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm)
  have hr : c * x % m % c = c * x % m - c * j := mod_of_mem (by omega) (by omega)
  unfold Nat.ModEq at hA
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hA, hr, hjlo]; omega
  · rw [hA, hr, hjhi]; omega
  · exact (ceil_div_eq (by omega) (by omega)).symm

/-- Euclid step, backwards: a hit y of the smaller problem gives the hit ⌈(m · y + lo) / c⌉. -/
theorem euclid_backward {c m lo hi y : ℕ} (hc : 0 < c) (hhi : hi < m) (hle : lo ≤ hi)
    (hk : hi < c * ((lo + c - 1) / c)) (hy : Hit (negMod m c) c (lo % c) (hi % c) y) :
    Hit c m lo hi ((m * y + lo + c - 1) / c) := by
  obtain ⟨j, hj1, hj2, hjlo, hjhi⟩ := gap_structure hc hle hk
  unfold Hit at hy
  rw [hjlo, hjhi] at hy
  -- T = m · y + c · j + s is a multiple of c, where s = negMod · y mod c.
  have hdvd : c ∣ m * y + (c * j + negMod m c * y % c) := by
    have h1 : c ∣ negMod m c * y + m * y := by
      rw [← Nat.add_mul]; exact Dvd.dvd.mul_right (dvd_negMod_add m hc) _
    have h2 := Nat.div_add_mod (negMod m c * y) c
    have h3 : negMod m c * y + m * y
        = c * (negMod m c * y / c - j) + (m * y + (c * j + negMod m c * y % c)) ∨
        c * (negMod m c * y / c) + (m * y + negMod m c * y % c) = negMod m c * y + m * y := by
      right; omega
    rcases h3 with h3 | h3
    · rw [h3] at h1; exact (Nat.dvd_add_right (Dvd.intro _ rfl)).mp h1
    · rw [← h3] at h1
      have h4 : c ∣ m * y + negMod m c * y % c := (Nat.dvd_add_right (Dvd.intro _ rfl)).mp h1
      have h5 : m * y + (c * j + negMod m c * y % c) = c * j + (m * y + negMod m c * y % c) := by
        ring
      rw [h5]
      exact Nat.dvd_add (Dvd.intro j rfl) h4
  obtain ⟨w, hw⟩ := hdvd
  have hxw : (m * y + lo + c - 1) / c = w := ceil_div_eq (by omega) (by omega)
  rw [hxw]
  unfold Hit
  rw [← hw, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem ceil_mono {m lo c y y' : ℕ} (h : y ≤ y') :
    (m * y + lo + c - 1) / c ≤ (m * y' + lo + c - 1) / c := by
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_left m h
  omega

/-! ### modfirst is correct -/

/-- **modfirst is correct.** Whenever modfirst finishes, its answer is the least hit, or
there is no hit. -/
theorem modfirst_correct (fuel a m lo hi : ℕ) (r : Option ℕ)
    (h : modfirst fuel a m lo hi = some r) : FirstHit a m lo hi r := by
  induction fuel generalizing a m lo hi r with
  | zero => simp [modfirst] at h
  | succ fuel ih =>
    simp only [modfirst] at h
    split_ifs at h with h0 h1 h2 h3 h4 h5
    · cases h; subst h0; exact firstHit_zero a m hi
    · cases h; exact firstHit_empty h1
    · cases h; exact firstHit_mod_zero (by omega) h3
    · -- Reflect.
      have hc : a % m < m := Nat.mod_lt _ (by omega)
      have := ih _ _ _ _ _ h
      rwa [firstHit_congr r (fun x => (hit_reflect hc (by omega) (by omega)).trans
        (hit_mod a m lo hi x))] at this
    · -- Answer directly.
      cases h
      rw [← firstHit_congr _ (fun x => hit_mod a m lo hi x)]
      exact firstHit_direct (Nat.pos_of_ne_zero h3) (by omega) h5
    · -- Recurse on the modulus a mod m.
      have hc : 0 < a % m := Nat.pos_of_ne_zero h3
      have hhi : hi < m := by omega
      have hle : lo ≤ hi := by omega
      have hk : hi < a % m * ((lo + a % m - 1) / (a % m)) := by omega
      rw [← firstHit_congr _ (fun x => hit_mod a m lo hi x)]
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      have hsub := ih _ _ _ _ _ hr'
      cases r' with
      | none =>
        intro x hx
        exact hsub _ (euclid_forward hc hle hk hx).1
      | some y =>
        obtain ⟨hy, hmin⟩ := hsub
        refine ⟨euclid_backward hc hhi hle hk hy, fun x hx => ?_⟩
        obtain ⟨hx1, hx2⟩ := euclid_forward hc hle hk hx
        rw [hx2]
        exact ceil_mono (hmin _ hx1)

end Uscale
