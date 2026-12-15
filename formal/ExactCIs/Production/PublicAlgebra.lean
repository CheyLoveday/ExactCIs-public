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

/-- Enclose the exponential multipliers used for a narrow log interval. -/
theorem narrow_exp_bounds {h : ℝ} (hh : h < 1) :
    1 - h ≤ Real.exp (-h) ∧ Real.exp h ≤ 1 / (1 - h) := by
  have hlo : 1 - h ≤ Real.exp (-h) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-h)
  refine ⟨hlo, (le_div_iff₀ (sub_pos.mpr hh)).2 ?_⟩
  calc
    Real.exp h * (1 - h) ≤ Real.exp h * Real.exp (-h) :=
      mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem narrow_log_enclosure {lo x hi h : ℝ}
    (hlo : 0 ≤ lo) (hlx : lo ≤ x) (hxh : x ≤ hi) (hh : h < 1) :
    lo * (1 - h) ≤ x * Real.exp (-h) ∧
      x * Real.exp h ≤ hi / (1 - h) := by
  have hx : 0 ≤ x := hlo.trans hlx
  have ⟨hl, hu⟩ := narrow_exp_bounds hh
  constructor
  · exact (mul_le_mul_of_nonneg_right hlx (sub_pos.mpr hh).le).trans
      (mul_le_mul_of_nonneg_left hl hx)
  · calc
      x * Real.exp h ≤ x * (1 / (1 - h)) := mul_le_mul_of_nonneg_left hu hx
      _ = x / (1 - h) := by rw [mul_one_div]
      _ ≤ hi / (1 - h) := div_le_div_of_nonneg_right hxh (sub_pos.mpr hh).le

/-- The larger-width branch encloses every narrow interval through the cutoff. -/
theorem narrow_cutoff_containment {lo hi h cutoff oldLo oldHi : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hw : h ≤ cutoff) (hc : cutoff < 1) :
    min oldLo (lo * (1 - cutoff)) ≤ lo * (1 - h) ∧
      hi / (1 - h) ≤ max oldHi (hi / (1 - cutoff)) := by
  have hden : 1 - cutoff ≤ 1 - h := sub_le_sub_left hw 1
  exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left hden hlo),
    (div_le_div_of_nonneg_left hhi (sub_pos.mpr hc) hden).trans (le_max_right _ _)⟩

theorem pooled_ratio_bounds {al a ah bl b bh : ℝ} (hal : 0 ≤ al)
    (hla : al ≤ a) (hah : a ≤ ah) (hbl : 0 < bl) (hlb : bl ≤ b) (hbh : b ≤ bh) :
    al / bh ≤ a / b ∧ a / b ≤ ah / bl := by
  have hb : 0 < b := hbl.trans_le hlb
  have ha : 0 ≤ a := hal.trans hla
  constructor
  · exact (div_le_div_of_nonneg_left hal hb hbh).trans
      (div_le_div_of_nonneg_right hla hb.le)
  · exact (div_le_div_of_nonneg_left ha hbl hlb).trans
      (div_le_div_of_nonneg_right hah hbl.le)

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
