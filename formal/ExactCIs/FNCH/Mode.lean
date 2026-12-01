/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chey Loveday
-/
import ExactCIs.FNCH.Recurrence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.SuccPred.Archimedean

/-! Exact FNCH ratio, log-concavity and mode selection on fixed-margin support. -/

namespace ExactCIs.FNCH.Mode

noncomputable section

def lower (n0 events : ℕ) : ℕ := events - n0
def upper (n1 events : ℕ) : ℕ := min n1 events

theorem mem_support_iff {n1 n0 events k : ℕ} :
    k ∈ Support.valid n1 n0 events ↔ lower n0 events ≤ k ∧ k ≤ upper n1 events := by
  rw [Support.mem_valid_iff]
  simp only [lower, upper, le_min_iff]
  tauto

theorem bounds_ordered {n1 n0 events : ℕ} (feasible : events ≤ n1 + n0) :
    lower n0 events ≤ upper n1 events := by
  simp only [lower, upper, le_min_iff]
  omega

/-- Mathematical adjacent odds-ratio multiplier at a feasible predecessor. -/
def ratio (n1 n0 events : ℕ) (theta : ℝ) (k : ℕ) : ℝ :=
  (((n1 : ℝ) - k) / (k + 1)) * (((events : ℝ) - k) / ((n0 : ℝ) - events + k + 1)) * theta

def weight (n1 n0 events : ℕ) (theta : ℝ) (k : ℕ) : ℝ :=
  Recurrence.unnormalizedWeight n1 n0 k (events - k) theta

private theorem denominator_pos {n0 events k : ℕ} (start : lower n0 events ≤ k) :
    0 < (n0 : ℝ) - events + k + 1 := by
  have h : events ≤ n0 + k := by unfold lower at start; omega
  have hr : (events : ℝ) ≤ (n0 : ℝ) + k := by exact_mod_cast h
  linarith

private theorem fraction_lt {u v x y : ℝ} (numerator : u < v) (small_pos : 0 < u)
    (denominator : y ≤ x) (large_pos : 0 < y) : u / x < v / y := by
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_left small_pos.le large_pos denominator)
    (div_lt_div_of_pos_right numerator large_pos)

theorem ratio_pos {n1 n0 events k : ℕ} {theta : ℝ} (theta_pos : 0 < theta)
    (start : lower n0 events ≤ k) (stop : k < upper n1 events) :
    0 < ratio n1 n0 events theta k := by
  have hk1 : (k : ℝ) < n1 := by exact_mod_cast lt_of_lt_of_le stop (min_le_left _ _)
  have hke : (k : ℝ) < events := by exact_mod_cast lt_of_lt_of_le stop (min_le_right _ _)
  unfold ratio
  exact mul_pos
    (mul_pos (div_pos (sub_pos.mpr hk1) (by positivity))
      (div_pos (sub_pos.mpr hke) (denominator_pos start))) theta_pos

/-- The exact log expression used by the prepared ratio array, including
the log-odds shift used by its mode search. -/
theorem log_ratio_eq {n1 n0 events k : ℕ} {theta : ℝ} (theta_pos : 0 < theta)
    (start : lower n0 events ≤ k) (stop : k < upper n1 events) :
    Real.log (ratio n1 n0 events theta k) =
      Real.log ((n1 : ℝ) - k) - Real.log ((k : ℝ) + 1) +
      Real.log ((events : ℝ) - k) - Real.log ((n0 : ℝ) - events + k + 1) +
      Real.log theta := by
  have hk1 : (k : ℝ) < n1 := by exact_mod_cast lt_of_lt_of_le stop (min_le_left _ _)
  have hke : (k : ℝ) < events := by exact_mod_cast lt_of_lt_of_le stop (min_le_right _ _)
  have a := sub_pos.mpr hk1
  have b : 0 < (k : ℝ) + 1 := by positivity
  have c := sub_pos.mpr hke
  have d := denominator_pos start
  have first := ne_of_gt (div_pos a b)
  have second := ne_of_gt (div_pos c d)
  unfold ratio
  rw [Real.log_mul (mul_ne_zero first second) (ne_of_gt theta_pos),
    Real.log_mul first second, Real.log_div (ne_of_gt a) (ne_of_gt b),
    Real.log_div (ne_of_gt c) (ne_of_gt d)]
  ring

theorem log_ratio_pos_iff {n1 n0 events k : ℕ} {theta : ℝ} (theta_pos : 0 < theta)
    (start : lower n0 events ≤ k) (stop : k < upper n1 events) :
    0 < Real.log (ratio n1 n0 events theta k) ↔ 1 < ratio n1 n0 events theta k :=
  Real.log_pos_iff (ratio_pos theta_pos start stop).le

/-- Strict decrease at every pair of feasible predecessor indices. -/
theorem ratio_strict_decrease {n1 n0 events i j : ℕ} {theta : ℝ}
    (theta_pos : 0 < theta) (start : lower n0 events ≤ i) (order : i < j)
    (stop : j < upper n1 events) :
    ratio n1 n0 events theta j < ratio n1 n0 events theta i := by
  have hij : (i : ℝ) < j := by exact_mod_cast order
  have hj1 : (j : ℝ) < n1 := by exact_mod_cast lt_of_lt_of_le stop (min_le_left _ _)
  have hje : (j : ℝ) < events := by exact_mod_cast lt_of_lt_of_le stop (min_le_right _ _)
  have left_factor : ((n1 : ℝ) - j) / (j + 1) < ((n1 : ℝ) - i) / (i + 1) :=
    fraction_lt (by linarith) (sub_pos.mpr hj1) (by linarith) (by positivity)
  have right_factor : ((events : ℝ) - j) / ((n0 : ℝ) - events + j + 1) <
      ((events : ℝ) - i) / ((n0 : ℝ) - events + i + 1) :=
    fraction_lt (by linarith) (sub_pos.mpr hje) (by linarith) (denominator_pos start)
  have positive_right :
      0 < ((events : ℝ) - j) / ((n0 : ℝ) - events + j + 1) :=
    div_pos (sub_pos.mpr hje) (denominator_pos (start.trans order.le))
  have positive_left : 0 < ((n1 : ℝ) - i) / (i + 1) :=
    div_pos (sub_pos.mpr (hij.trans hj1)) (by positivity)
  unfold ratio
  exact mul_lt_mul_of_pos_right
    (lt_trans (mul_lt_mul_of_pos_right left_factor positive_right)
      (mul_lt_mul_of_pos_left right_factor positive_left)) theta_pos

theorem weight_pos {n1 n0 events k : ℕ} {theta : ℝ} (theta_pos : 0 < theta)
    (start : lower n0 events ≤ k) (stop : k ≤ upper n1 events) :
    0 < weight n1 n0 events theta k := by
  obtain ⟨h_first, h_lower, h_events⟩ :=
    Support.mem_valid_iff.mp (mem_support_iff.mpr ⟨start, stop⟩)
  have h_second : events - k ≤ n0 := by omega
  unfold weight Recurrence.unnormalizedWeight
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos h_first)
    (by exact_mod_cast Nat.choose_pos h_second)) (pow_pos theta_pos _)

theorem weight_succ_eq {n1 n0 events k : ℕ} {theta : ℝ} (theta_pos : 0 < theta)
    (start : lower n0 events ≤ k) (stop : k < upper n1 events) :
    weight n1 n0 events theta (k + 1) =
      weight n1 n0 events theta k * ratio n1 n0 events theta k := by
  have h_first := lt_of_lt_of_le stop (min_le_left _ _)
  have h_events := lt_of_lt_of_le stop (min_le_right _ _)
  let r := events - (k + 1)
  have hr : r + 1 = events - k := by dsimp [r]; omega
  have hr0 : r < n0 := by dsimp [r]; unfold lower at start; omega
  have hrE : (r : ℝ) = (events : ℝ) - (k + 1) := by
    dsimp [r]
    rw [Nat.cast_sub (Nat.succ_le_of_lt h_events)]
    push_cast
    rfl
  have numerator : (↑(r + 1) : ℝ) = (events : ℝ) - k := by
    rw [hr, Nat.cast_sub h_events.le]
  have denominator : (↑(n0 - r) : ℝ) = (n0 : ℝ) - events + k + 1 := by
    rw [Nat.cast_sub hr0.le, hrE]
    ring
  have h := Recurrence.adjacentWeight n1 n0 k r theta h_first hr0 theta_pos
  rw [numerator, denominator, Nat.cast_sub h_first.le] at h
  push_cast at h
  unfold weight ratio
  rw [← hr]
  calc
    _ = _ := h
    _ = _ := by ring

/-- Strict log-concavity at each feasible consecutive triple. -/
theorem weight_strict_logConcave {n1 n0 events k : ℕ} {theta : ℝ} (theta_pos : 0 < theta)
    (start : lower n0 events ≤ k) (stop : k + 1 < upper n1 events) :
    weight n1 n0 events theta k * weight n1 n0 events theta (k + 2) <
      weight n1 n0 events theta (k + 1) ^ 2 := by
  have step := weight_succ_eq theta_pos start (lt_trans (Nat.lt_succ_self k) stop)
  have next := weight_succ_eq theta_pos (start.trans (Nat.le_succ k)) stop
  have decrease := ratio_strict_decrease theta_pos start (Nat.lt_succ_self k) stop
  have k_stop : k ≤ upper n1 events := (Nat.le_succ k).trans stop.le
  have coeff_pos := mul_pos (weight_pos theta_pos start k_stop)
    (weight_pos theta_pos (start.trans (Nat.le_succ k)) stop.le)
  rw [show k + 2 = k + 1 + 1 by omega, next]
  calc
    _ = (weight n1 n0 events theta k * weight n1 n0 events theta (k + 1)) *
        ratio n1 n0 events theta (k + 1) := by ring
    _ < (weight n1 n0 events theta k * weight n1 n0 events theta (k + 1)) *
        ratio n1 n0 events theta k := mul_lt_mul_of_pos_left decrease coeff_pos
    _ = _ := by nlinarith [congrArg (fun x : ℝ => x * weight n1 n0 events theta (k + 1)) step]

private def crossingCandidates (n1 n0 events : ℕ) (theta : ℝ) : Finset ℕ :=
  (Finset.Icc (lower n0 events) (upper n1 events)).filter fun k =>
    k = upper n1 events ∨ ratio n1 n0 events theta k ≤ 1

/-- The first non-increasing adjacent pair selects the lower of equal maxima.
The support's last point is selected if every adjacent pair increases. -/
theorem exists_firstCrossing {n1 n0 events : ℕ} {theta : ℝ}
    (theta_pos : 0 < theta) (feasible : events ≤ n1 + n0) :
    ∃ mode ∈ Support.valid n1 n0 events,
      (∀ k, lower n0 events ≤ k → k < mode → 1 < ratio n1 n0 events theta k) ∧
      (∀ k, mode ≤ k → k < upper n1 events → ratio n1 n0 events theta k ≤ 1) := by
  classical
  let lo := lower n0 events
  let hi := upper n1 events
  let s := crossingCandidates n1 n0 events theta
  have hi_mem : hi ∈ s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bounds_ordered feasible, le_rfl⟩, Or.inl rfl⟩
  let mode := s.min' ⟨hi, hi_mem⟩
  have hmem := Finset.min'_mem s ⟨hi, hi_mem⟩
  have hmode := Finset.mem_filter.mp hmem
  have hb := Finset.mem_Icc.mp hmode.1
  refine ⟨mode, mem_support_iff.mpr hb, ?_, ?_⟩
  · intro k hk hkm
    by_contra! hn
    have kh : k ≤ hi := hkm.le.trans hb.2
    exact (not_le_of_gt hkm) (Finset.min'_le s k
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, kh⟩, Or.inr hn⟩))
  · intro k hm kh
    have mode_lt_hi : mode < hi := hm.trans_lt kh
    have hm0 := hmode.2.resolve_left (ne_of_lt mode_lt_hi)
    rcases hm.eq_or_lt with rfl | strict
    · exact hm0
    · exact (ratio_strict_decrease theta_pos hb.1 strict kh).le.trans hm0

/-- At either a strict mode or the first of two adjacent tied modes, walking
away from the selected index never increases the exact unnormalised mass. -/
theorem exists_unimodal {n1 n0 events : ℕ} {theta : ℝ}
    (theta_pos : 0 < theta) (feasible : events ≤ n1 + n0) :
    ∃ mode ∈ Support.valid n1 n0 events,
      StrictMonoOn (weight n1 n0 events theta) (Set.Icc (lower n0 events) mode) ∧
      AntitoneOn (weight n1 n0 events theta) (Set.Icc mode (upper n1 events)) := by
  obtain ⟨mode, hm, before, after⟩ := exists_firstCrossing theta_pos feasible
  obtain ⟨hm_lo, hm_hi⟩ := mem_support_iff.mp hm
  refine ⟨mode, hm, ?_, ?_⟩
  · apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro k _ hk hsucc
    have hkm : k < mode := Nat.lt_of_succ_le hsucc.2
    have stop := hkm.trans_le hm_hi
    change weight n1 n0 events theta k < weight n1 n0 events theta (k + 1)
    rw [weight_succ_eq theta_pos hk.1 stop]
    have pos := weight_pos theta_pos hk.1 stop.le
    simpa using mul_lt_mul_of_pos_left (before k hk.1 hkm) pos
  · apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro k _ hk hsucc
    have stop : k < upper n1 events := Nat.lt_of_succ_le hsucc.2
    have start := hm_lo.trans hk.1
    change weight n1 n0 events theta (k + 1) ≤ weight n1 n0 events theta k
    rw [weight_succ_eq theta_pos start stop]
    have nonneg := (weight_pos theta_pos start stop.le).le
    simpa using mul_le_mul_of_nonneg_left (after k hk.1 stop) nonneg

/-- A selected mode maximises the exact mass on its full support. -/
theorem exists_mode {n1 n0 events : ℕ} {theta : ℝ}
    (theta_pos : 0 < theta) (feasible : events ≤ n1 + n0) :
    ∃ mode ∈ Support.valid n1 n0 events, ∀ k ∈ Support.valid n1 n0 events,
      weight n1 n0 events theta k ≤ weight n1 n0 events theta mode := by
  obtain ⟨mode, hm, increasing, decreasing⟩ := exists_unimodal theta_pos feasible
  obtain ⟨hm_lo, hm_hi⟩ := mem_support_iff.mp hm
  refine ⟨mode, hm, fun k hk => ?_⟩
  obtain ⟨hk_lo, hk_hi⟩ := mem_support_iff.mp hk
  rcases le_total k mode with left | right
  · exact increasing.monotoneOn ⟨hk_lo, left⟩ ⟨hm_lo, le_rfl⟩ left
  · exact decreasing ⟨le_rfl, hm_hi⟩ ⟨right, hk_hi⟩ right

/-- The exact adjacent tie has ratio one. Strict decrease makes this possible
at at most one feasible predecessor. -/
theorem weight_succ_eq_iff_ratio_eq_one {n1 n0 events k : ℕ} {theta : ℝ}
    (theta_pos : 0 < theta) (start : lower n0 events ≤ k) (stop : k < upper n1 events) :
    weight n1 n0 events theta (k + 1) = weight n1 n0 events theta k ↔
      ratio n1 n0 events theta k = 1 := by
  rw [weight_succ_eq theta_pos start stop]
  refine ⟨fun h => ?_, fun h => by rw [h, mul_one]⟩
  exact mul_left_cancel₀ (ne_of_gt (weight_pos theta_pos start stop.le)) (by simpa using h)

theorem singleton_support {n1 n0 events : ℕ}
    (single : lower n0 events = upper n1 events) :
    Support.valid n1 n0 events = {lower n0 events} := by
  ext k
  rw [mem_support_iff, ← single, Finset.mem_singleton]
  omega

theorem one_step_support {n1 n0 events : ℕ}
    (adjacent : lower n0 events + 1 = upper n1 events) :
    Support.valid n1 n0 events = {lower n0 events, lower n0 events + 1} := by
  ext k
  rw [mem_support_iff, ← adjacent, Finset.mem_insert, Finset.mem_singleton]
  omega

end

end ExactCIs.FNCH.Mode
