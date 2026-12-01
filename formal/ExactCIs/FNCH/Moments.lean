/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chey Loveday
-/
import ExactCIs.FNCH.Recurrence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The finite FNCH mean derivative in the log-odds parameter. -/

open scoped BigOperators

namespace ExactCIs.FNCH.Moments

noncomputable section

/-- Exact unnormalised raw moment of a finite exponential family. -/
def momentSum (support : Finset ℕ) (base : ℕ → ℝ) (order : ℕ) (eta : ℝ) : ℝ :=
  ∑ k ∈ support, (k : ℝ) ^ order * base k * Real.exp ((k : ℝ) * eta)

/-- Exact normalised mean in the log parameter. -/
def mean (support : Finset ℕ) (base : ℕ → ℝ) (eta : ℝ) : ℝ :=
  momentSum support base 1 eta / momentSum support base 0 eta

/-- Exact central second moment, expressed using the same centered sum as Python. -/
def variance (support : Finset ℕ) (base : ℕ → ℝ) (eta : ℝ) : ℝ :=
  ∑ k ∈ support, ((k : ℝ) - mean support base eta) ^ 2 *
    (base k * Real.exp ((k : ℝ) * eta) / momentSum support base 0 eta)

theorem momentSum_zero_pos {support : Finset ℕ} {base : ℕ → ℝ}
    (nonempty : support.Nonempty) (base_pos : ∀ k ∈ support, 0 < base k)
    (eta : ℝ) : 0 < momentSum support base 0 eta := by
  unfold momentSum
  exact Finset.sum_pos
    (fun k hk => mul_pos (mul_pos (by simp) (base_pos k hk)) (Real.exp_pos _))
    nonempty

theorem hasDerivAt_momentSum (support : Finset ℕ) (base : ℕ → ℝ)
    (order : ℕ) (eta : ℝ) :
    HasDerivAt (momentSum support base order) (momentSum support base (order + 1) eta) eta := by
  unfold momentSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have linear : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) eta := by
    simpa using (hasDerivAt_id' eta).const_mul (k : ℝ)
  have exp_comp : HasDerivAt (fun t : ℝ => Real.exp ((k : ℝ) * t))
      (Real.exp ((k : ℝ) * eta) * (k : ℝ)) eta :=
    (Real.hasDerivAt_exp ((k : ℝ) * eta)).comp eta linear
  convert exp_comp.const_mul ((k : ℝ) ^ order * base k) using 1
  rw [pow_succ]
  ring

/-- The quotient used in differentiation equals the sum of the count times
the normalized mass on each support point. -/
theorem mean_eq_weighted_sum (support : Finset ℕ) (base : ℕ → ℝ) (eta : ℝ) :
    mean support base eta = ∑ k ∈ support,
      (k : ℝ) * (base k * Real.exp ((k : ℝ) * eta) / momentSum support base 0 eta) := by
  unfold mean
  rw [momentSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pow_one, mul_div_assoc, mul_assoc]

theorem variance_eq_raw_moments (support : Finset ℕ) (base : ℕ → ℝ) (eta : ℝ)
    (normalizer_ne : momentSum support base 0 eta ≠ 0) :
    variance support base eta =
      momentSum support base 2 eta / momentSum support base 0 eta - mean support base eta ^ 2 := by
  let z := momentSum support base 0 eta
  let m := mean support base eta
  change (∑ k ∈ support, ((k : ℝ) - m) ^ 2 *
    (base k * Real.exp ((k : ℝ) * eta) / z)) = momentSum support base 2 eta / z - m ^ 2
  have expand : ∀ k : ℕ,
      ((k : ℝ) - m) ^ 2 * (base k * Real.exp ((k : ℝ) * eta) / z) =
        (((k : ℝ) ^ 2 * base k * Real.exp ((k : ℝ) * eta)) -
          (2 * m) * ((k : ℝ) ^ 1 * base k * Real.exp ((k : ℝ) * eta)) +
          m ^ 2 * ((k : ℝ) ^ 0 * base k * Real.exp ((k : ℝ) * eta))) / z := by
    intro k
    ring
  simp_rw [expand]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  change (momentSum support base 2 eta - 2 * m * momentSum support base 1 eta + m ^ 2 * z) / z =
    momentSum support base 2 eta / z - m ^ 2
  change z ≠ 0 at normalizer_ne
  dsimp only [m, mean]
  change (momentSum support base 2 eta - 2 * (momentSum support base 1 eta / z) *
      momentSum support base 1 eta + (momentSum support base 1 eta / z) ^ 2 * z) / z =
    momentSum support base 2 eta / z - (momentSum support base 1 eta / z) ^ 2
  field_simp
  ring

theorem hasDerivAt_mean_eq_variance {support : Finset ℕ} {base : ℕ → ℝ}
    (nonempty : support.Nonempty) (base_pos : ∀ k ∈ support, 0 < base k)
    (eta : ℝ) : HasDerivAt (mean support base) (variance support base eta) eta := by
  have z_ne := ne_of_gt (momentSum_zero_pos nonempty base_pos eta)
  rw [variance_eq_raw_moments support base eta z_ne]
  unfold mean
  have divided := (hasDerivAt_momentSum support base 1 eta).div
    (hasDerivAt_momentSum support base 0 eta) z_ne
  convert divided using 1
  norm_num1
  field_simp

def baseWeight (n1 n0 events k : ℕ) : ℝ :=
  (n1.choose k : ℝ) * (n0.choose (events - k) : ℝ)

theorem weight_eq_exponential (n1 n0 events k : ℕ) (eta : ℝ) :
    baseWeight n1 n0 events k * Real.exp ((k : ℝ) * eta) =
      Recurrence.unnormalizedWeight n1 n0 k (events - k) (Real.exp eta) := by
  rw [Real.exp_nat_mul]
  rfl

/-- The exact FNCH family on valid fixed-margin support at `theta = exp eta`.
The centered variance is the derivative of the exact conditional mean. -/
theorem hasDerivAt_fnchMean (n1 n0 events : ℕ) (feasible : events ≤ n1 + n0) (eta : ℝ) :
    HasDerivAt (mean (Support.valid n1 n0 events) (baseWeight n1 n0 events))
      (variance (Support.valid n1 n0 events) (baseWeight n1 n0 events) eta) eta := by
  apply hasDerivAt_mean_eq_variance _ _ eta
  · refine ⟨events - n0, ?_⟩
    rw [Support.mem_valid_iff]
    omega
  · intro k member
    obtain ⟨h_first, h_lower, h_events⟩ := Support.mem_valid_iff.mp member
    have h_second : events - k ≤ n0 := by omega
    exact mul_pos (by exact_mod_cast Nat.choose_pos h_first)
      (by exact_mod_cast Nat.choose_pos h_second)

end

end ExactCIs.FNCH.Moments
