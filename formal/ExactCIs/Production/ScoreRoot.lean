import ExactCIs.Production.PublicAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-! Exact selection and feasibility of the Koopman–Nam roots. -/

namespace ExactCIs.Production.ScoreRoot

noncomputable def coefficientB (a b c d r : ℝ) :=
  r * (a + b + c) + (a + c + d)

noncomputable def quadratic (A B C p : ℝ) := A * p ^ 2 - B * p + C

theorem value_at_one (a b c d r : ℝ) :
    quadratic (r * (a + b + c + d)) (coefficientB a b c d r) (a + c) 1 =
      (r - 1) * d := by
  unfold quadratic coefficientB
  ring

theorem value_at_inverse (a b c d r : ℝ) (hr : 0 < r) :
    quadratic (r * (a + b + c + d)) (coefficientB a b c d r) (a + c) r⁻¹ =
      (r⁻¹ - 1) * b := by
  unfold quadratic coefficientB
  field_simp
  ring

theorem feasible_cap_sign (a b c d r : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < r) :
    quadratic (r * (a + b + c + d)) (coefficientB a b c d r) (a + c) (min 1 r⁻¹) ≤ 0 := by
  by_cases h : r ≤ 1
  · have inv_bound : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr h
    rw [min_eq_left inv_bound, value_at_one]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd
  · have inv_bound : r⁻¹ ≤ 1 := (inv_le_one₀ hr).mpr (le_of_lt (lt_of_not_ge h))
    rw [min_eq_right inv_bound, value_at_inverse a b c d r hr]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr inv_bound) hb

theorem smaller_root {A B C s : ℝ} (hA : 0 < A)
    (hs : s ^ 2 = B ^ 2 - 4 * A * C) (hd : 0 < B + s) :
    2 * C / (B + s) = (B - s) / (2 * A) := by
  field_simp
  nlinarith [hs]

theorem smaller_root_feasible {A B C s cap : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hs₀ : 0 ≤ s)
    (hs : s ^ 2 = B ^ 2 - 4 * A * C) (hd : 0 < B + s)
    (hcap : quadratic A B C cap ≤ 0) :
    2 * C / (B + s) ∈ Set.Icc (0 : ℝ) cap := by
  have hsmall := smaller_root hA hs hd
  refine ⟨PublicAlgebra.score_root_nonnegative hC hd, ?_⟩
  rw [hsmall]
  have horder : (B - s) / (2 * A) ≤ (B + s) / (2 * A) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have factor : quadratic A B C cap =
      A * (cap - (B - s) / (2 * A)) * (cap - (B + s) / (2 * A)) := by
    unfold quadratic
    field_simp
    linear_combination hs
  by_contra h
  have h₁ : cap - (B - s) / (2 * A) < 0 := sub_neg.mpr (lt_of_not_ge h)
  have h₂ : cap - (B + s) / (2 * A) < 0 := sub_neg.mpr ((lt_of_not_ge h).trans_le horder)
  rw [factor] at hcap
  exact (not_lt_of_ge hcap) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA h₁) h₂)

/-- Dividing the quadratic coefficients by a positive ratio multiplies
the square-root term by the same reciprocal. -/
theorem scaled_root {B C s r : ℝ} (hr : 0 < r) (hd : 0 < B + s) :
    2 * (C / r) / (B / r + s / r) = 2 * C / (B + s) := by
  rw [← add_div]
  field_simp [hr.ne', hd.ne']

theorem scales_discriminant {A B C r : ℝ} (hr : 0 < r) :
    (B / r) ^ 2 - 4 * (A / r) * (C / r) = (B ^ 2 - 4 * A * C) / r ^ 2 := by
  field_simp

theorem feasible_clamp {p r : ℝ} (range : p ∈ Set.Icc (0 : ℝ) (min 1 r⁻¹)) :
    min 1 (min r⁻¹ (max 0 p)) = p := by
  rw [max_eq_right range.1, min_eq_right (range.2.trans (min_le_right ..)),
    min_eq_right (range.2.trans (min_le_left ..))]

/-- The installed unscaled branch computes this discriminant by addition. -/
theorem additive_discriminant (a b c d r : ℝ) :
    coefficientB a b c d r ^ 2 - 4 * (r * (a + b + c + d)) * (a + c) =
      ((a + c + d) - r * (a + b + c)) ^ 2 + 4 * r * b * d := by
  unfold coefficientB
  ring

theorem table_root (a b c d r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : 0 < a + b + c + d) (hr : 0 < r) :
    let A := r * (a + b + c + d)
    let B := coefficientB a b c d r
    let C := a + c
    let s := √(B ^ 2 - 4 * A * C)
    let p := 2 * C / (B + s)
    quadratic A B C p = 0 ∧ p ∈ Set.Icc (0 : ℝ) (min 1 r⁻¹) ∧
      p = (B - s) / (2 * A) := by
  dsimp only
  have hdisc : 0 ≤ coefficientB a b c d r ^ 2 - 4 * (r * (a + b + c + d)) * (a + c) := by
    rw [additive_discriminant]
    positivity
  have hB : 0 < coefficientB a b c d r := by
    unfold coefficientB
    by_cases h : 0 < a + c + d
    · exact add_pos_of_nonneg_of_pos (by positivity) h
    · have h' : 0 < a + b + c := by linarith
      exact add_pos_of_pos_of_nonneg (mul_pos hr h') (by positivity)
  have hs := Real.sq_sqrt hdisc
  have hsn := Real.sqrt_nonneg (coefficientB a b c d r ^ 2 -
    4 * (r * (a + b + c + d)) * (a + c))
  have hp := add_pos_of_pos_of_nonneg hB hsn
  refine ⟨?_, smaller_root_feasible (mul_pos hr hn) (add_nonneg ha hc) hsn hs hp
    (feasible_cap_sign a b c d r hb hd hr), smaller_root (mul_pos hr hn) hs hp⟩
  exact PublicAlgebra.score_root_equation hs hp.ne'

/-- Re-express the restricted likelihood equation in the failure risk.
This is the polynomial used to compute small failure risks directly. -/
theorem complement_quadratic (a b c d r q : ℝ) :
    quadratic (r * (a + b + c + d)) (coefficientB a b c d r) (a + c) (1 - q) =
      r * (a + b + c + d) * q ^ 2 +
        ((1 - r) * (a + b + c + 2 * d) - (b + d)) * q - d * (1 - r) := by
  unfold quadratic coefficientB
  ring

/-- The form evaluated with exact binary64 ratio and integer counts. -/
theorem complement_linear (a b c d r : ℝ) :
    (1 - r) * (a + b + c + 2 * d) - (b + d) =
      a + c + d - (a + b + c + 2 * d) * r := by ring

/-- The restricted likelihood equation makes the score variance affine in p. -/
theorem score_variance_reduced {a c n m r p : ℝ}
    (hn : n ≠ 0) (hm : m ≠ 0)
    (hroot : r * (n + m) * p ^ 2 - (a + m + r * (n + c)) * p + a + c = 0) :
    r * p * (1 - r * p) / n + r ^ 2 * p * (1 - p) / m =
      r / (n * m) * (a + c - (a + r * c) * p) := by
  field_simp
  linear_combination -r * hroot

/-- Substitution of the smaller root into the squared score comparison. -/
theorem cleared_score_comparison {A B C S K T : ℝ} (hA : A ≠ 0) (s : ℝ) :
    2 * A * (T ^ 2 - K * (C - S * ((B - s) / (2 * A)))) =
      (2 * A * (T ^ 2 - K * C) + K * S * B) - K * S * s := by
  field_simp
  ring

/-- A negative rational term loses the comparison against a nonnegative radical. -/
theorem radical_comparison_negative {P Q D : ℝ} (hP : P < 0) (hQ : 0 ≤ Q) :
    P - Q * √D < 0 := by
  linarith [mul_nonneg hQ (Real.sqrt_nonneg D)]

/-- Nonnegative terms give the same order and equality after squaring. -/
theorem radical_comparison_squared {P Q D : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    (P - Q * √D < 0 ↔ P ^ 2 - Q ^ 2 * D < 0) ∧
      (P - Q * √D = 0 ↔ P ^ 2 - Q ^ 2 * D = 0) := by
  have hs := mul_nonneg hQ (Real.sqrt_nonneg D)
  have he : (Q * √D) ^ 2 = Q ^ 2 * D := by rw [mul_pow, Real.sq_sqrt hD]
  constructor
  · rw [← he, sub_neg, sub_neg]
    exact sq_lt_sq₀ hP hs |>.symm
  · rw [← he, sub_eq_zero, sub_eq_zero]
    constructor
    · intro h
      rw [h]
    · intro h
      exact (le_antisymm ((sq_le_sq₀ hP hs).mp h.le) ((sq_le_sq₀ hs hP).mp h.ge))

/-- With every observation an event, the lower endpoint lies below one
and solves the squared score using risks `(r, 1)`. -/
theorem all_event_lower {n z₂ : ℝ} (hn : 0 < n) (hz : 0 < z₂) :
    let r := 1 - z₂ / (n + z₂)
    r ∈ Set.Ioo (0 : ℝ) 1 ∧ n * (r⁻¹ - 1) = z₂ := by
  dsimp only
  have hsum := add_pos hn hz
  have hratio : 1 - z₂ / (n + z₂) = n / (n + z₂) := by
    rw [← div_self hsum.ne', ← sub_div, add_sub_cancel_right]
  rw [hratio]
  refine ⟨⟨div_pos hn hsum, (div_lt_one hsum).2 (lt_add_of_pos_right n hz)⟩, ?_⟩
  rw [inv_div]
  field_simp
  ring

/-- With every observation an event, the upper endpoint lies above one
and solves the squared score using risks `(1, 1/r)`. -/
theorem all_event_upper {n z₂ : ℝ} (hn : 0 < n) (hz : 0 < z₂) :
    let r := 1 + z₂ / n
    1 < r ∧ n * (r - 1) = z₂ := by
  dsimp only
  refine ⟨lt_add_of_pos_right 1 (div_pos hz hn), ?_⟩
  field_simp
  ring

end ExactCIs.Production.ScoreRoot
