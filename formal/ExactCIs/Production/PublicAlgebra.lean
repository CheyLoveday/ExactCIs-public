import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real-arithmetic contracts for the implemented interval and point formulas.
The score quadratic uses the same coefficient convention as both Python
scaling branches. -/

namespace ExactCIs.Production.PublicAlgebra

open scoped BigOperators

theorem or_swap (a b c d : ℝ) : (c * b) / (d * a) = ((a * d) / (b * c))⁻¹ := by
  rw [inv_div, mul_comm c, mul_comm d]

theorem rr_swap (a b c d : ℝ) :
    (c / (c + d)) / (a / (a + b)) = ((a / (a + b)) / (c / (c + d)))⁻¹ := by
  rw [inv_div]

theorem corrected_positive {x : ℝ} (hx : 0 ≤ x) : 0 < x + 1 / 2 := by
  linarith

theorem wald_or_variance_nonnegative {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ 1 / a + 1 / b + 1 / c + 1 / d := by
  positivity

theorem wald_rr_variance_nonnegative {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) :
    0 ≤ b / (a * (a + b)) + d / (c * (c + d)) := by
  positivity

theorem wald_exp_order {centre halfWidth : ℝ} (h : 0 ≤ halfWidth) :
    0 < Real.exp (centre - halfWidth) ∧
      Real.exp (centre - halfWidth) ≤ Real.exp (centre + halfWidth) := by
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩

theorem wald_exp_reciprocal (centre halfWidth : ℝ) :
    Real.exp (-centre - halfWidth) = (Real.exp (centre + halfWidth))⁻¹ ∧
      Real.exp (-centre + halfWidth) = (Real.exp (centre - halfWidth))⁻¹ := by
  constructor
  · rw [← Real.exp_neg]
    congr 1
    ring
  · rw [← Real.exp_neg]
    congr 1
    ring

/-- Rationalised smaller root used in both score-RR branches. -/
theorem score_root_equation {A B C s : ℝ}
    (hs : s ^ 2 = B ^ 2 - 4 * A * C) (hd : B + s ≠ 0) :
    A * (2 * C / (B + s)) ^ 2 - B * (2 * C / (B + s)) + C = 0 := by
  have h : 4 * A * C + s ^ 2 - B ^ 2 = 0 := by linarith
  field_simp
  linear_combination C * h

theorem score_root_nonnegative {B C s : ℝ} (hc : 0 ≤ C) (hd : 0 < B + s) :
    0 ≤ 2 * C / (B + s) := by
  positivity

theorem score_quadratic_group_swap (a b c d r p : ℝ) :
    r * (a + b + c + d) * p ^ 2 -
        (r * (a + b + c) + (a + c + d)) * p + (a + c) =
      (a + b + c + d) * p * (r * p) -
        ((c + d + a) * p + (c + a + b) * (r * p)) + (c + a) := by
  ring

section Pooling
variable {ι : Type*}

/-- Group exchange swaps the two pooled Mantel–Haenszel cross-products. -/
theorem mh_swap (S : Finset ι) (a b c d N : ι → ℝ) :
    (∑ i ∈ S, c i * b i / N i) / (∑ i ∈ S, d i * a i / N i) =
      ((∑ i ∈ S, a i * d i / N i) / (∑ i ∈ S, b i * c i / N i))⁻¹ := by
  rw [inv_div]
  simp only [mul_comm]

noncomputable def rbg (S : Finset ι) (ad bc P Q : ι → ℝ) : ℝ :=
  (1 / 2) *
    ((∑ i ∈ S, P i * ad i) / (∑ i ∈ S, ad i) ^ 2 +
      (∑ i ∈ S, (P i * bc i + Q i * ad i)) / ((∑ i ∈ S, ad i) * ∑ i ∈ S, bc i) +
      (∑ i ∈ S, Q i * bc i) / (∑ i ∈ S, bc i) ^ 2)

theorem rbg_swap (S : Finset ι) (ad bc P Q : ι → ℝ) :
    rbg S bc ad Q P = rbg S ad bc P Q := by
  have h : (∑ i ∈ S, (Q i * ad i + P i * bc i)) =
      ∑ i ∈ S, (P i * bc i + Q i * ad i) :=
    Finset.sum_congr rfl fun i _ => add_comm _ _
  simp only [rbg, h, mul_comm (∑ i ∈ S, bc i) (∑ i ∈ S, ad i)]
  ring

end Pooling

end ExactCIs.Production.PublicAlgebra
