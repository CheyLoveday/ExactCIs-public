import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed control test used by the packaged rational-cell hull.
The coordinates below are local to a dyadic cell. The callers that restrict
or clear denominators must establish equality up to positive scale. -/

namespace ExactCIs.Production.RationalCell

open scoped BigOperators

def basis (n i : ℕ) (u : ℝ) : ℝ :=
  (n.choose i : ℝ) * u ^ i * (1 - u) ^ (n - i)

def curve (n : ℕ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), c i * basis n i u

theorem basis_nonnegative (n i : ℕ) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    0 ≤ basis n i u := by
  have h : 0 ≤ 1 - u := sub_nonneg.mpr h₁
  unfold basis
  positivity

theorem basis_positive (n i : ℕ) (hi : i ≤ n) {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) :
    0 < basis n i u := by
  have h : 0 < 1 - u := sub_pos.mpr h₁
  have hc : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  exact mul_pos (mul_pos hc (pow_pos h₀ _)) (pow_pos h _)

@[simp] theorem curve_zero (n : ℕ) (c : ℕ → ℝ) : curve n c 0 = c 0 := by
  unfold curve
  rw [Finset.sum_eq_single 0]
  · simp [basis]
  · intro i _ h
    simp [basis, zero_pow h]
  · simp

@[simp] theorem curve_one (n : ℕ) (c : ℕ → ℝ) : curve n c 1 = c n := by
  unfold curve
  rw [Finset.sum_eq_single n]
  · simp [basis]
  · intro i hi h
    have ilt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h
    simp [basis, zero_pow (Nat.sub_ne_zero_iff_lt.mpr ilt)]
  · simp

theorem curve_nonpositive (n : ℕ) (c : ℕ → ℝ) (hc : ∀ i ≤ n, c i ≤ 0)
    {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) : curve n c u ≤ 0 := by
  exact Finset.sum_nonpos fun i hi =>
    mul_nonpos_of_nonpos_of_nonneg (hc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (basis_nonnegative n i h₀ h₁)

theorem curve_negative (n : ℕ) (c : ℕ → ℝ) (hc : ∀ i ≤ n, c i ≤ 0)
    (hs : ∃ i ≤ n, c i < 0) {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) :
    curve n c u < 0 := by
  obtain ⟨i, hi, hci⟩ := hs
  unfold curve
  apply Finset.sum_neg'
  · exact fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (basis_nonnegative n j h₀.le h₁.le)
  · exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi),
      mul_neg_of_neg_of_pos hci (basis_positive n i hi h₀ h₁)⟩

def tensor (m n : ℕ) (c : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  curve n (fun j => curve m (fun i => c i j) u) v

/-- Nonpositive controls and two strictly negative nuisance endpoint
columns imply strict rejection at every point of the closed nuisance cell.
At structural effect endpoints the checker uses separate null tests. -/
theorem tensor_negative (m n : ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ i ≤ m, ∀ j ≤ n, c i j ≤ 0) {u v : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (left : curve m (fun i => c i 0) u < 0)
    (right : curve m (fun i => c i n) u < 0) :
    tensor m n c u v < 0 := by
  rcases eq_or_lt_of_le hv₀ with h | h
  · simpa [tensor, ← h] using left
  rcases eq_or_lt_of_le hv₁ with k | k
  · simpa [tensor, k] using right
  · exact curve_negative n _ (fun j hj =>
        curve_nonpositive m _ (fun i hi => hc i hi j hj) hu₀ hu₁)
      ⟨0, Nat.zero_le n, left⟩ h k

/-- The effect-cell sign predicate checks a negative control for the
interior and a negative endpoint control wherever the endpoint belongs
to this finite effect chart. -/
theorem tensor_negative_from_controls (m n : ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ i ≤ m, ∀ j ≤ n, c i j ≤ 0)
    (hl : ∃ i ≤ m, c i 0 < 0) (hr : ∃ i ≤ m, c i n < 0)
    {u v : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (uLeft : u = 0 → c 0 0 < 0 ∧ c 0 n < 0)
    (uRight : u = 1 → c m 0 < 0 ∧ c m n < 0) :
    tensor m n c u v < 0 := by
  apply tensor_negative m n c hc hu₀ hu₁ hv₀ hv₁
  · rcases eq_or_lt_of_le hu₀ with h | h
    · simpa [← h] using (uLeft h.symm).1
    rcases eq_or_lt_of_le hu₁ with k | k
    · simpa [k] using (uRight k).1
    exact curve_negative m _ (fun i hi => hc i hi 0 (Nat.zero_le _)) hl h k
  · rcases eq_or_lt_of_le hu₀ with h | h
    · simpa [← h] using (uLeft h.symm).2
    rcases eq_or_lt_of_le hu₁ with k | k
    · simpa [k] using (uRight k).2
    exact curve_negative m _ (fun i hi => hc i hi n le_rfl) hr h k

/-! The Python split keeps the triangle integral and scales each
returned edge to a common denominator. -/

def midpointRow : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, c, i => c i
  | k + 1, c, i => midpointRow k c i + midpointRow k c (i + 1)

noncomputable def interpolateRow (u : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, c, i => c i
  | k + 1, c, i =>
      (1 - u) * interpolateRow u k c i + u * interpolateRow u k c (i + 1)

theorem midpoint_row_scale (k : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    (midpointRow k c i : ℝ) =
      (2 : ℝ) ^ k * interpolateRow (1 / 2) k (fun j => c j) i := by
  induction k generalizing i with
  | zero => simp [midpointRow, interpolateRow]
  | succ k ih =>
    simp only [midpointRow, interpolateRow, Int.cast_add, ih, pow_succ]
    ring

theorem left_midpoint_edge (n i : ℕ) (hi : i ≤ n) (c : ℕ → ℤ) :
    (((2 : ℤ) ^ (n - i) * midpointRow i c 0 : ℤ) : ℝ) =
      (2 : ℝ) ^ n * interpolateRow (1 / 2) i (fun j => c j) 0 := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, midpoint_row_scale, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hi]

theorem right_midpoint_edge (n i : ℕ) (hi : i ≤ n) (c : ℕ → ℤ) :
    (((2 : ℤ) ^ i * midpointRow (n - i) c i : ℤ) : ℝ) =
      (2 : ℝ) ^ n * interpolateRow (1 / 2) (n - i) (fun j => c j) i := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, midpoint_row_scale, ← mul_assoc,
    ← pow_add, Nat.add_sub_of_le hi]

/-- A strict sign survives positive coefficient and probability denominators.
An upper-mask numerator dominates every possible actual ordered numerator. -/
theorem cleared_upper_mask_rejects {numerator upper normaliser level scale : ℝ}
    (hUpper : numerator ≤ upper) (hNormaliser : 0 < normaliser)
    (hScale : 0 < scale) (hSign : scale * (upper - level * normaliser) < 0) :
    numerator / normaliser < level := by
  have h : upper - level * normaliser < 0 :=
    lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonneg hScale.le hn)) hSign
  exact (div_lt_iff₀ hNormaliser).mpr (hUpper.trans_lt (sub_neg.mp h))

end ExactCIs.Production.RationalCell
