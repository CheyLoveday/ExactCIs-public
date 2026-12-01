import Mathlib

/-! Exact algebra behind the two stable Koopman--Nam discriminant branches. -/

namespace ExactCIs.KoopmanNam

/-- First-group total in the package table orientation. -/
def n1 (a b : ℝ) : ℝ := a + b

/-- Second-group total in the package table orientation. -/
def n0 (c d : ℝ) : ℝ := c + d

/-- Full sample total in the package table orientation. -/
def total (a b c d : ℝ) : ℝ := n1 a b + n0 c d

/-- The elementary cancellation-resistant square identity. -/
theorem square_difference (x y : ℝ) :
    (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y := by
  ring

/-- The table identity that turns the naïve discriminant into a sum of
squares. It has exactly the orientation used by `score.py`. -/
theorem table_identity (a b c d : ℝ) :
    (a + n0 c d) * (n1 a b + c) - total a b c d * (a + c) = b * d := by
  simp only [n1, n0, total]
  ring

/-- Naïve discriminant after scaling the ratio branch by `1 / ratio`. -/
noncomputable def upperNaiveDiscriminant (a b c d ratio : ℝ) : ℝ :=
  (n1 a b + c + (a + n0 c d) / ratio) ^ 2 -
    4 * total a b c d * ((a + c) / ratio)

/-- Cancellation-resistant discriminant used when `ratio ≥ 1`. -/
noncomputable def upperStableDiscriminant (a b c d ratio : ℝ) : ℝ :=
  ((a + n0 c d) / ratio - (n1 a b + c)) ^ 2 + 4 * b * d / ratio

/-- The upper scaling branch preserves the exact quadratic discriminant. -/
theorem upper_branch_discriminant_identity (a b c d ratio : ℝ)
    (ratio_ne_zero : ratio ≠ 0) :
    upperNaiveDiscriminant a b c d ratio =
      upperStableDiscriminant a b c d ratio := by
  simp only [upperNaiveDiscriminant, upperStableDiscriminant, n1, n0, total]
  field_simp
  ring

/-- The upper stable discriminant is nonnegative for nonnegative counts and a
positive tested ratio. -/
theorem upper_stable_discriminant_nonnegative {a b c d ratio : ℝ}
    (b_nonnegative : 0 ≤ b) (d_nonnegative : 0 ≤ d) (ratio_positive : 0 < ratio) :
    0 ≤ upperStableDiscriminant a b c d ratio := by
  unfold upperStableDiscriminant
  positivity

/-- Naïve discriminant in the lower-ratio scaling branch. -/
def lowerNaiveDiscriminant (a b c d ratio : ℝ) : ℝ :=
  (ratio * (n1 a b + c) + a + n0 c d) ^ 2 -
    4 * ratio * total a b c d * (a + c)

/-- Cancellation-resistant discriminant used when `0 < ratio < 1`. -/
def lowerStableDiscriminant (a b c d ratio : ℝ) : ℝ :=
  ((a + n0 c d) - ratio * (n1 a b + c)) ^ 2 + 4 * ratio * b * d

/-- The lower scaling branch preserves the exact quadratic discriminant. -/
theorem lower_branch_discriminant_identity (a b c d ratio : ℝ) :
    lowerNaiveDiscriminant a b c d ratio =
      lowerStableDiscriminant a b c d ratio := by
  simp only [lowerNaiveDiscriminant, lowerStableDiscriminant, n1, n0, total]
  ring

/-- The lower stable discriminant is nonnegative for nonnegative counts and a
positive tested ratio. -/
theorem lower_stable_discriminant_nonnegative {a b c d ratio : ℝ}
    (b_nonnegative : 0 ≤ b) (d_nonnegative : 0 ≤ d) (ratio_nonnegative : 0 ≤ ratio) :
    0 ≤ lowerStableDiscriminant a b c d ratio := by
  unfold lowerStableDiscriminant
  positivity

end ExactCIs.KoopmanNam
