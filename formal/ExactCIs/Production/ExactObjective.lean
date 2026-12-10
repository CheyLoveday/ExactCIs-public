import ExactCIs.Production.BernsteinRestriction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Sum

/-! Identities at the exact arithmetic boundary of the Python objectives. -/

namespace ExactCIs.Production.ExactObjective

open scoped BigOperators
open RationalCell

theorem integer_weight_scale (n x : ℕ) (hx : x ≤ n)
    (w a b : ℝ) (hb : 0 < b) :
    (w * a ^ x * b ^ (n - x)) / b ^ n = w * (a / b) ^ x := by
  have hs : b ^ n = b ^ x * b ^ (n - x) := by
    rw [← pow_add, Nat.add_sub_of_le hx]
  rw [hs, div_pow]
  field_simp [hb.ne']

theorem inclusive_cross_product {tail observed total observedTotal : ℝ}
    (ht : 0 < total) (ho : 0 < observedTotal) :
    tail * observedTotal ≤ observed * total ↔ tail / total ≤ observed / observedTotal :=
  (div_le_div_iff₀ ht ho).symm

/-- The integer division used to clear the basis denominators is exact. -/
theorem choose_scale (n i : ℕ) (hi : i ≤ n) :
    let common := ∏ j ∈ Finset.range (n + 1), n.choose j
    0 < common ∧
      (common / n.choose i : ℕ) * n.choose i = common := by
  dsimp only
  refine ⟨Finset.prod_pos (fun j hj => Nat.choose_pos
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))), ?_⟩
  exact Nat.div_mul_cancel (Finset.dvd_prod_of_mem _
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)))

/-- Normalising a degree-n coefficient by its binomial factor exactly
cancels the basis binomial. A common multiplier remains outside the sum. -/
theorem scaled_controls (n : ℕ) (r : ℕ → ℝ) (scale s : ℝ) :
    curve n (fun i => r i * (scale / n.choose i)) s =
      scale * ∑ i ∈ Finset.range (n + 1), r i * s ^ i * (1 - s) ^ (n - i) := by
  unfold curve
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).ne'
  unfold basis
  field_simp

/-- Summing products into coefficient i+j yields the product of the two
homogeneous comparison polynomials over the entire compact effect chart. -/
theorem convolution_identity (m n : ℕ) (a b : ℕ → ℝ) (s : ℝ) :
    let pairs := Finset.range (m + 1) ×ˢ Finset.range (n + 1)
    (∑ k ∈ Finset.range (m + n + 1),
      (∑ ij ∈ pairs.filter (fun ij => ij.1 + ij.2 = k), a ij.1 * b ij.2) *
        s ^ k * (1 - s) ^ (m + n - k)) =
      (∑ i ∈ Finset.range (m + 1), a i * s ^ i * (1 - s) ^ (m - i)) *
        (∑ j ∈ Finset.range (n + 1), b j * s ^ j * (1 - s) ^ (n - j)) := by
  let pairs := Finset.range (m + 1) ×ˢ Finset.range (n + 1)
  let deg : ℕ × ℕ → ℕ := fun ij => ij.1 + ij.2
  let f : ℕ × ℕ → ℝ := fun ij => a ij.1 * b ij.2 *
    s ^ deg ij * (1 - s) ^ (m + n - deg ij)
  have maps : ∀ ij ∈ pairs, deg ij ∈ Finset.range (m + n + 1) := by
    intro ij hij
    have h := Finset.mem_product.mp hij
    have hi := Finset.mem_range.mp h.1
    have hj := Finset.mem_range.mp h.2
    exact Finset.mem_range.mpr (by dsimp [deg]; omega)
  change (∑ k ∈ Finset.range (m + n + 1),
      (∑ ij ∈ pairs.filter (fun ij => deg ij = k), a ij.1 * b ij.2) *
        s ^ k * (1 - s) ^ (m + n - k)) = _
  calc
    _ = ∑ k ∈ Finset.range (m + n + 1), ∑ ij ∈ pairs.filter (fun ij => deg ij = k), f ij := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      simp only [f, (Finset.mem_filter.mp hij).2]
    _ = ∑ ij ∈ pairs, f ij := Finset.sum_fiberwise_of_maps_to maps f
    _ = _ := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro ij hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      simp only [f, deg, pow_add,
        show m + n - (ij.1 + ij.2) = m - ij.1 + (n - ij.2) by omega]
      ring

/-- Substituting beta=s/(1-s) into an ordinary degree-n polynomial produces
its homogeneous degree-n expression after clearing the positive denominator. -/
theorem compact_power (n x : ℕ) (hx : x ≤ n) {s : ℝ} (hs : s < 1) :
    (s / (1 - s)) ^ x * (1 - s) ^ n = s ^ x * (1 - s) ^ (n - x) := by
  have h := integer_weight_scale n x hx 1 s (1 - s) (sub_pos.mpr hs)
  simp only [one_mul, div_eq_iff (pow_ne_zero n (sub_ne_zero.mpr hs.ne'))] at h
  exact h.symm

noncomputable def compactDenominator (s q : ℝ) : ℝ := (1 - s) * (1 - q) + s * q

theorem compact_denominator_pos {s q : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 < compactDenominator s q := by
  unfold compactDenominator
  rcases eq_or_lt_of_le hq with h | h
  · rw [← h]
    simpa using sub_pos.mpr hs'
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs'.le) (sub_nonneg.mpr hq')) (mul_pos hs h)

noncomputable def binomial (n x : ℕ) (p : ℝ) : ℝ :=
  (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)

theorem compact_product_mass (n₁ n₀ x y : ℕ) (hx : x ≤ n₁) (hy : y ≤ n₀)
    {s q : ℝ} (hs : 0 < s) (hs' : s < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    binomial n₁ x (s * q / compactDenominator s q) * binomial n₀ y q =
      ((n₁.choose x : ℝ) * (n₀.choose y : ℝ) *
        s ^ x * (1 - s) ^ (n₁ - x) * q ^ (x + y) *
        (1 - q) ^ (n₁ + n₀ - (x + y))) / compactDenominator s q ^ n₁ := by
  let z := compactDenominator s q
  have hz : z ≠ 0 := (compact_denominator_pos hs hs' hq hq').ne'
  have hn : 1 - s * q / z = (1 - s) * (1 - q) / z := by
    field_simp
    simp only [z, compactDenominator]
    ring
  change binomial n₁ x (s * q / z) * binomial n₀ y q = _
  unfold binomial
  rw [hn, div_pow, div_pow, mul_pow, mul_pow, pow_add,
    show n₁ + n₀ - (x + y) = (n₁ - x) + (n₀ - y) by omega, pow_add]
  change _ =
    ((n₁.choose x : ℝ) * (n₀.choose y : ℝ) *
      s ^ x * (1 - s) ^ (n₁ - x) * (q ^ x * q ^ y) *
      ((1 - q) ^ (n₁ - x) * (1 - q) ^ (n₀ - y))) / z ^ n₁
  rw [show z ^ n₁ = z ^ x * z ^ (n₁ - x) by rw [← pow_add, Nat.add_sub_of_le hx]]
  field_simp

/-- The signed weights used by the fixed-null polynomial and the cell tensor. -/
theorem cleared_threshold {ι : Type*} (space : Finset ι) (mass : ι → ℝ)
    (mask : ι → Prop) [DecidablePred mask] (a b : ℝ) :
    (∑ i ∈ space, (if mask i then b - a else -a) * mass i) =
      b * (∑ i ∈ space.filter mask, mass i) - a * (∑ i ∈ space, mass i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> ring

/-- Every possible member remains in the upper mask. Inclusive ties belong
to the left sum and are retained unless strict positivity was certified. -/
theorem upper_mask_dominates {ι : Type*} (space : Finset ι)
    (mass difference : ι → ℝ) (excluded : ι → Bool)
    (hm : ∀ i ∈ space, 0 ≤ mass i)
    (hout : ∀ i ∈ space, excluded i = true → 0 < difference i) :
    (∑ i ∈ space.filter (fun i => difference i ≤ 0), mass i) ≤
      ∑ i ∈ space.filter (fun i => excluded i = false), mass i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨his, hd⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨his, ?_⟩
    cases h : excluded i
    · rfl
    · exact False.elim ((not_lt_of_ge hd) (hout i his h))
  · intro i hi _
    exact hm i (Finset.mem_filter.mp hi).1

/-- Filling column x+y of row x is a renaming of the finite outcome
sum. Each legal outcome contributes once, including either zero count. -/
theorem margin_row_sum (m n x : ℕ) (hx : x ≤ m) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (m + n + 1),
      if x ≤ j ∧ j - x ≤ n then f (j - x) else 0) =
      ∑ y ∈ Finset.range (n + 1), f y := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j - x) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2.2; omega)
  · intro a ha b hb h
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    omega
  · intro y hy
    have hy' := Finset.mem_range.mp hy
    exact ⟨x + y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega, by omega⟩, by omega⟩
  · intro j _
    rfl

noncomputable def diagonal (width : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j ∧ j - i ≤ width then w i (j - i) else 0

/-- The installed objective puts each signed binomial weight in row x and
column x+y and clears two positive basis denominators. -/
theorem diagonal_tensor (m n : ℕ) (w : ℕ → ℕ → ℝ) (k l s q : ℝ) :
    tensor m (m + n) (fun i j =>
        (diagonal n w i j * (l / (m + n).choose j)) * (k / m.choose i)) s q =
      k * l * ∑ i ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (n + 1),
        w i y * q ^ (i + y) * (1 - q) ^ (m + n - (i + y)) *
          s ^ i * (1 - s) ^ (m - i) := by
  rw [BernsteinRestriction.tensor_transpose]
  have linear : ∀ (degree : ℕ) (f : ℕ → ℝ) (a u : ℝ),
      curve degree (fun i => f i * a) u = curve degree f u * a := by
    intro degree f a u
    unfold curve
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have inner : ∀ i, curve (m + n) (fun j =>
        (diagonal n w i j * (l / (m + n).choose j)) * (k / m.choose i)) q =
      (l * ∑ j ∈ Finset.range (m + n + 1),
        diagonal n w i j * q ^ j * (1 - q) ^ (m + n - j)) * (k / m.choose i) := by
    intro i
    rw [linear, scaled_controls]
  unfold tensor
  simp only [inner]
  rw [scaled_controls, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have diagonalSum :
      (∑ j ∈ Finset.range (m + n + 1),
        diagonal n w i j * q ^ j * (1 - q) ^ (m + n - j)) =
        ∑ y ∈ Finset.range (n + 1), w i y * q ^ (i + y) * (1 - q) ^ (m + n - (i + y)) := by
    rw [← margin_row_sum m n i hx]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hd : i ≤ j ∧ j - i ≤ n
    · have he : i + (j - i) = j := by omega
      simp [diagonal, hd, he]
    · have he : ¬ (i ≤ j ∧ j ≤ n + i) := by omega
      simp [diagonal, he]
  rw [diagonalSum, mul_assoc, mul_assoc (a := l), Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- If every nuisance leaf replays with a negative restricted tensor,
then the entire closed nuisance interval is rejected for this finite effect.
The final implication consumes the exact mass identity and upper-mask bound. -/
theorem cell_rejection (m n : ℕ) (c : ℕ → ℕ → ℤ) (p : List Bool)
    (cover : List (List Bool))
    (complete : DyadicReplay.cursorAccepts 0 1 (cover.map DyadicReplay.segment) = true)
    {s : ℝ}
    (effect : s ∈ Set.Icc ((DyadicReplay.segment p).1 : ℝ) ((DyadicReplay.segment p).2 : ℝ))
    (finite : 0 < s ∧ s < 1)
    (negative : ∀ r ∈ cover,
      let d := fun i j =>
        BernsteinRestriction.restrictInteger n
          (fun k => BernsteinRestriction.restrictInteger m (fun t => c t k) p i) r j
      (∀ i ≤ m, ∀ j ≤ n, d i j ≤ 0) ∧
      (∃ i ≤ m, d i 0 < 0) ∧ (∃ i ≤ m, d i n < 0) ∧
      (true ∈ p → d 0 0 < 0 ∧ d 0 n < 0) ∧
      (false ∈ p → d m 0 < 0 ∧ d m n < 0))
    {probability : ℝ → ℝ} {threshold : ℝ}
    (bounded : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      tensor m n (fun i j => c i j) s q < 0 → probability q < threshold) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1, probability q < threshold := by
  intro q hq
  apply bounded q hq
  obtain ⟨r, hr, leaf⟩ := DyadicReplay.path_partition_covers cover complete hq
  obtain ⟨u, hu, eqU⟩ := BernsteinRestriction.chart_surjective p effect
  obtain ⟨v, hv, eqV⟩ := BernsteinRestriction.chart_surjective r leaf
  obtain ⟨nonpos, low, high, lowEdge, highEdge⟩ := negative r hr
  have corners := BernsteinRestriction.finite_boundary_requires_check p finite.1 finite.2
  rw [← eqU, ← eqV]
  apply BernsteinRestriction.restricted_tensor_negative
  apply tensor_negative_from_controls _ _ _
    (fun i hi j hj => by exact_mod_cast (nonpos i hi j hj))
    (by obtain ⟨i, hi, h⟩ := low; exact ⟨i, hi, by exact_mod_cast h⟩)
    (by obtain ⟨i, hi, h⟩ := high; exact ⟨i, hi, by exact_mod_cast h⟩)
    hu.1 hu.2 hv.1 hv.2
  · rintro rfl
    have equal : s = ((DyadicReplay.segment p).1 : ℝ) := by
      rw [← eqU]
      simp [BernsteinRestriction.chart_index, DyadicReplay.segment, Rat.cast_pow]
    obtain ⟨h₀, h₁⟩ := lowEdge (corners.1 equal)
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩
  · rintro rfl
    have equal : s = ((DyadicReplay.segment p).2 : ℝ) := by
      rw [← eqU]
      simp [BernsteinRestriction.chart_index, DyadicReplay.segment, Rat.cast_pow]
    obtain ⟨h₀, h₁⟩ := highEdge (corners.2 equal)
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩

/-- Connect a negative upper-mask tensor to rejection of the inclusive event.
The tensor identity uses the same compact normalizer as the probability sum. -/
theorem reject_from_upper_mask_tensor {ι : Type*} (space : Finset ι)
    (mass difference : ι → ℝ) (excluded : ι → Bool)
    (hm : ∀ i ∈ space, 0 ≤ mass i)
    (hout : ∀ i ∈ space, excluded i = true → 0 < difference i)
    {s q alpha scale value : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (hscale : 0 < scale)
    (identity : value = scale *
      ((∑ i ∈ space.filter (fun i => excluded i = false), mass i) -
        alpha * compactDenominator s q ^ m))
    (negative : value < 0) :
    (∑ i ∈ space.filter (fun i => difference i ≤ 0), mass i) /
      compactDenominator s q ^ m < alpha := by
  have hz : 0 < compactDenominator s q ^ m :=
    pow_pos (compact_denominator_pos hs hs' hq.1 hq.2) _
  have hupper := upper_mask_dominates space mass difference excluded hm hout
  have hdiff :
      (∑ i ∈ space.filter (fun i => excluded i = false), mass i) -
        alpha * compactDenominator s q ^ m < 0 := by
    by_contra! h
    exact (not_lt_of_ge (identity.symm ▸ mul_nonneg hscale.le h)) negative
  apply (div_lt_iff₀ hz).mpr
  exact hupper.trans_lt (sub_neg.mp hdiff)

/-- The raw compact-chart mass used in a row of the installed tensor. -/
noncomputable def compactNumerator (m n : ℕ) (s q : ℝ) (xy : ℕ × ℕ) : ℝ :=
  (m.choose xy.1 : ℝ) * (n.choose xy.2 : ℝ) *
    s ^ xy.1 * (1 - s) ^ (m - xy.1) * q ^ (xy.1 + xy.2) *
    (1 - q) ^ (m + n - (xy.1 + xy.2))

private theorem binomial_sum (n : ℕ) (p : ℝ) :
    ∑ x ∈ Finset.range (n + 1), binomial n x p = 1 := by
  calc
    _ = (p + (1 - p)) ^ n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro x _
      unfold binomial
      ring
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

theorem compact_numerator_total (m n : ℕ) {s q : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∑ xy ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
      compactNumerator m n s q xy) = compactDenominator s q ^ m := by
  let z := compactDenominator s q
  have hz : 0 < z := compact_denominator_pos hs hs' hq.1 hq.2
  apply (div_eq_one_iff_eq (pow_ne_zero m hz.ne')).mp
  rw [div_eq_mul_inv, Finset.sum_mul]
  calc
    _ = ∑ xy ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
        binomial m xy.1 (s * q / z) * binomial n xy.2 q := by
      apply Finset.sum_congr rfl
      intro xy hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact (compact_product_mass m n xy.1 xy.2
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hs hs' hq.1 hq.2).symm
    _ = 1 := by
      rw [Finset.sum_product]
      change (∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (n + 1),
        binomial m x (s * q / z) * binomial n y q) = 1
      rw [← Finset.sum_mul_sum, binomial_sum, binomial_sum, mul_one]

/-- The signed upper-mask controls evaluate to the normalized event threshold
times positive basis scales and the compact denominator. -/
theorem upper_mask_tensor_identity (m n : ℕ) (excluded : ℕ × ℕ → Bool)
    (a b k l : ℝ) {s q : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : b ≠ 0) :
    let w := fun x y => (if excluded (x, y) = false then b - a else -a) *
      (m.choose x : ℝ) * (n.choose y : ℝ)
    tensor m (m + n) (fun i j =>
        (diagonal n w i j * (l / (m + n).choose j)) * (k / m.choose i)) s q =
      k * l * b * ((∑ xy ∈
        (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).filter (fun i => excluded i = false),
        compactNumerator m n s q xy) - (a / b) * compactDenominator s q ^ m) := by
  dsimp only
  rw [diagonal_tensor]
  have h := cleared_threshold (Finset.range (m + 1) ×ˢ Finset.range (n + 1))
    (compactNumerator m n s q) (fun xy => excluded xy = false) a b
  rw [compact_numerator_total m n hs hs' hq] at h
  have reindex :
      (∑ i ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (n + 1),
        ((if excluded (i, y) = false then b - a else -a) *
          (m.choose i : ℝ) * (n.choose y : ℝ)) *
          q ^ (i + y) * (1 - q) ^ (m + n - (i + y)) * s ^ i * (1 - s) ^ (m - i))
      = ∑ xy ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
          (if excluded xy = false then b - a else -a) * compactNumerator m n s q xy := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    unfold compactNumerator
    ring
  rw [reindex, h]
  field_simp

/-- Discharge the probability premise of cell rejection from the concrete
tensor layout and strict positivity of each excluded comparison. -/
theorem upper_mask_point_rejection (m n : ℕ) (excluded : ℕ × ℕ → Bool)
    (difference : ℕ × ℕ → ℝ) (a b k l : ℝ)
    (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    {s q : ℝ} (hs : 0 < s) (hs' : s < 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hout : ∀ xy ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
      excluded xy = true → 0 < difference xy) :
    let w := fun x y => (if excluded (x, y) = false then b - a else -a) *
      (m.choose x : ℝ) * (n.choose y : ℝ)
    tensor m (m + n) (fun i j =>
        (diagonal n w i j * (l / (m + n).choose j)) * (k / m.choose i)) s q < 0 →
      (∑ xy ∈ (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).filter
        (fun xy => difference xy ≤ 0), compactNumerator m n s q xy) /
          compactDenominator s q ^ m < a / b := by
  intro w negative
  apply reject_from_upper_mask_tensor _ _ difference excluded _ hout hs hs' hq m
    (mul_pos (mul_pos hk hl) hb) (upper_mask_tensor_identity m n excluded a b k l hs hs' hq hb.ne')
    negative
  intro xy _
  unfold compactNumerator
  have hs₀ := hs.le
  have hs₁ := sub_nonneg.mpr hs'.le
  have hq₀ := hq.1
  have hq₁ := sub_nonneg.mpr hq.2
  positivity

/-- A replayed nuisance cover rejects the finite effect for the inclusive
event when its integer controls are those of the upper mask. -/
theorem upper_mask_cell_rejection (m n : ℕ) (c : ℕ → ℕ → ℤ)
    (p : List Bool) (cover : List (List Bool))
    (complete : DyadicReplay.cursorAccepts 0 1 (cover.map DyadicReplay.segment) = true)
    {s : ℝ}
    (effect : s ∈ Set.Icc ((DyadicReplay.segment p).1 : ℝ) ((DyadicReplay.segment p).2 : ℝ))
    (finite : 0 < s ∧ s < 1)
    (negative : ∀ r ∈ cover,
      let d := fun i j =>
        BernsteinRestriction.restrictInteger (m + n)
          (fun t => BernsteinRestriction.restrictInteger m (fun u => c u t) p i) r j
      (∀ i ≤ m, ∀ j ≤ m + n, d i j ≤ 0) ∧
      (∃ i ≤ m, d i 0 < 0) ∧ (∃ i ≤ m, d i (m + n) < 0) ∧
      (true ∈ p → d 0 0 < 0 ∧ d 0 (m + n) < 0) ∧
      (false ∈ p → d m 0 < 0 ∧ d m (m + n) < 0))
    (excluded : ℕ × ℕ → Bool) (difference : ℕ × ℕ → ℝ)
    (a b k l : ℝ) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    (hout : ∀ xy ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
      excluded xy = true → 0 < difference xy)
    (controls : ∀ i j,
      let w := fun x y => (if excluded (x, y) = false then b - a else -a) *
        (m.choose x : ℝ) * (n.choose y : ℝ)
      (c i j : ℝ) = (diagonal n w i j * (l / (m + n).choose j)) * (k / m.choose i)) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1,
      (∑ xy ∈ (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).filter
        (fun xy => difference xy ≤ 0), compactNumerator m n s q xy) /
          compactDenominator s q ^ m < a / b := by
  refine cell_rejection m (m + n) c p cover complete effect finite negative ?_
  intro q hq hnegative
  exact upper_mask_point_rejection m n excluded difference a b k l hb hk hl
    finite.1 finite.2 hq hout (by simpa only [← controls] using hnegative)

/-- A pseudo-remainder elimination step multiplies the old remainder
by the positive absolute leading coefficient at a zero of the divisor.
The sign flip is applied only at the end of the division. -/
theorem pseudo_elimination_at_root {lead old divisor quotient content : ℝ}
    (hl : lead ≠ 0) (hc : 0 < content) (root : divisor = 0) :
    ((|lead| * old - quotient * divisor) / content < 0 ↔ old < 0) ∧
    ((|lead| * old - quotient * divisor) / content = 0 ↔ old = 0) := by
  have hp : 0 < |lead| / content := div_pos (abs_pos.mpr hl) hc
  have he : (|lead| * old - quotient * divisor) / content = (|lead| / content) * old := by
    rw [root]
    ring
  rw [he]
  constructor
  · constructor
    · intro h
      exact lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonneg hp.le hn)) h
    · exact mul_neg_of_pos_of_neg hp
  · simp [hp.ne']

end ExactCIs.Production.ExactObjective
