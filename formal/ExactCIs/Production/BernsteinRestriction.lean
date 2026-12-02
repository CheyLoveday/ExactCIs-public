/-
Copyright (c) 2026 ExactCIs Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: ExactCIs Contributors
-/
import ExactCIs.Production.RationalCell
import ExactCIs.Production.DyadicReplay
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Exact de Casteljau evaluation and restrictions

Only coefficients with indices at most the declared degree are inspected.
All arithmetic definitions specialize to executable rational arithmetic.
-/
namespace ExactCIs.Production.BernsteinRestriction

def casteljau {K : Type*} [CommRing K] : ℕ → (ℕ → K) → K → K
  | 0, c, _ => c 0
  | n + 1, c, x => (1 - x) * casteljau n c x +
      x * casteljau n (fun i => c (i + 1)) x

theorem casteljau_ext {K : Type*} [CommRing K] (n : ℕ) {c d : ℕ → K}
    (same : ∀ i ≤ n, c i = d i) (x : K) : casteljau n c x = casteljau n d x := by
  induction n generalizing c d with
  | zero => exact same 0 (by omega)
  | succ n ih =>
    simp only [casteljau]
    rw [ih (fun i hi => same i (by omega)), ih (fun i hi => same (i + 1) (by omega))]

theorem casteljau_linear {K : Type*} [CommRing K] (n : ℕ)
    (c d : ℕ → K) (a b x : K) :
    casteljau n (fun i => a * c i + b * d i) x =
      a * casteljau n c x + b * casteljau n d x := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih => simp only [casteljau, ih]; ring

theorem casteljau_constant {K : Type*} [CommRing K] (n : ℕ) (a x : K) :
    casteljau n (fun _ => a) x = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [casteljau, ih]; ring

theorem casteljau_zero {K : Type*} [CommRing K] (n : ℕ) (c : ℕ → K) :
    casteljau n c 0 = c 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [casteljau] using ih

theorem casteljau_one {K : Type*} [CommRing K] (n : ℕ) (c : ℕ → K) :
    casteljau n c 1 = c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [casteljau, ih]

def left {K : Type*} [CommRing K] (c : ℕ → K) (t : K) (i : ℕ) : K :=
  casteljau i c t

def right {K : Type*} [CommRing K] (n : ℕ) (c : ℕ → K) (t : K) (i : ℕ) : K :=
  casteljau (n - i) (fun j => c (i + j)) t

/-- The left de Casteljau edge represents the restriction `x = t*u`. -/
theorem left_identity {K : Type*} [CommRing K] (n : ℕ)
    (c : ℕ → K) (t u : K) :
    casteljau n (left c t) u = casteljau n c (t * u) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change (1 - u) * casteljau n (left c t) u +
      u * casteljau n (fun i => (1 - t) * left c t i +
        t * left (fun j => c (j + 1)) t i) u = _
    rw [casteljau_linear, ih, ih, casteljau]
    ring

/-- The right de Casteljau edge represents `x = t + (1-t)*u`. -/
theorem right_identity {K : Type*} [CommRing K] (n : ℕ)
    (c : ℕ → K) (t u : K) :
    casteljau n (right n c t) u = casteljau n c (t + (1 - t) * u) := by
  induction n generalizing c with
  | zero => simp [right, casteljau]
  | succ n ih =>
    have first : casteljau n (right (n + 1) c t) u =
        casteljau n (fun i => (1 - t) * right n c t i +
          t * right n (fun j => c (j + 1)) t i) u := by
      apply casteljau_ext
      intro i hi
      have idx : n + 1 - i = (n - i) + 1 := by omega
      simp only [right, idx, casteljau]
      congr 2
    have second : casteljau n (fun i => right (n + 1) c t (i + 1)) u =
        casteljau n (right n (fun j => c (j + 1)) t) u := by
      apply casteljau_ext
      intro i _
      simp only [right, Nat.add_sub_add_right]
      congr 1
      funext j
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [casteljau, first, second, casteljau_linear, ih, ih, casteljau]
    ring

/-- Convex-hull enclosure, including both closed endpoints. -/
theorem casteljau_basis (n k : ℕ) (x : ℝ) :
    casteljau n (fun i => if i = k then 1 else 0) x = RationalCell.basis n k x := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst k; simp [casteljau, RationalCell.basis]
    · simp [casteljau, RationalCell.basis, Ne.symm hk, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  | succ n ih =>
    cases k with
    | zero => simp [casteljau, ih, RationalCell.basis, casteljau_constant, pow_succ, mul_comm]
    | succ k =>
      simp only [casteljau, Nat.add_right_cancel_iff, ih]
      rcases lt_trichotomy k n with hk | hk | hk
      · have exponent : n - k = n - (k + 1) + 1 := by omega
        simp only [RationalCell.basis, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
        rw [exponent, pow_succ, pow_succ]
        ring
      · subst k
        simp [RationalCell.basis, pow_succ, mul_comm]
      · simp [RationalCell.basis, Nat.choose_eq_zero_of_lt hk,
          Nat.choose_eq_zero_of_lt (by omega : n < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

theorem casteljau_sum {ι K : Type*} [CommRing K] (s : Finset ι)
    (n : ℕ) (c : ι → ℕ → K) (x : K) :
    casteljau n (fun i => ∑ j ∈ s, c j i) x = ∑ j ∈ s, casteljau n (c j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [casteljau_constant]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h := casteljau_linear n (c a) (fun i => ∑ j ∈ s, c j i) 1 1 x
    simpa [ih] using h

theorem casteljau_scale {K : Type*} [CommRing K] (n : ℕ) (c : ℕ → K) (a x : K) :
    casteljau n (fun i => a * c i) x = a * casteljau n c x := by
  simpa using casteljau_linear n c (fun _ => 0) a 0 x

/-- Correspondence with the literal binomial Bernstein basis used by U0. -/
theorem basis_representation (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    casteljau n c x = ∑ k ∈ Finset.range (n + 1), c k * RationalCell.basis n k x := by
  classical
  calc
    casteljau n c x = casteljau n (fun i =>
        ∑ k ∈ Finset.range (n + 1), c k * (if i = k then 1 else 0)) x := by
      apply casteljau_ext
      intro i hi
      simp only [mul_ite, mul_one, mul_zero]
      symm
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Ne.symm h]
      · intro h
        exact False.elim (h (Finset.mem_range.mpr (by omega)))
    _ = _ := by
      rw [casteljau_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [casteljau_scale, casteljau_basis]


open RationalCell

theorem interpolation_eq (n : ℕ) (c : ℕ → ℝ) (u : ℝ) (i : ℕ) :
    interpolateRow u n c i = casteljau n (fun j => c (i + j)) u := by
  induction n generalizing i with
  | zero => simp [interpolateRow, casteljau]
  | succ n ih =>
    simp only [interpolateRow, ih, casteljau]
    congr 2
    apply casteljau_ext
    intro j _
    congr 1
    omega

/-- The exact integer controls emitted by the left half of Python's split. -/
def leftInteger (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  (2 : ℤ) ^ (n - i) * midpointRow i c 0

/-- The reversed right edge of the same midpoint triangle. -/
def rightInteger (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  (2 : ℤ) ^ i * midpointRow (n - i) c i

theorem left_integer_identity (n : ℕ) (c : ℕ → ℤ) (u : ℝ) :
    curve n (fun i => leftInteger n c i) u =
      (2 : ℝ) ^ n * curve n (fun i => c i) (u / 2) := by
  change (∑ i ∈ Finset.range (n + 1), (leftInteger n c i : ℝ) * basis n i u) = _
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ n * left (fun j => (c j : ℝ)) (1 / 2) i) * basis n i u := by
      apply Finset.sum_congr rfl
      intro i hi
      have ile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [leftInteger, left_midpoint_edge n i ile, interpolation_eq]
      simp [left]
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      unfold curve
      rw [← basis_representation, ← basis_representation, left_identity]
      congr 2
      ring

theorem right_integer_identity (n : ℕ) (c : ℕ → ℤ) (u : ℝ) :
    curve n (fun i => rightInteger n c i) u =
      (2 : ℝ) ^ n * curve n (fun i => c i) ((1 + u) / 2) := by
  change (∑ i ∈ Finset.range (n + 1), (rightInteger n c i : ℝ) * basis n i u) = _
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ n * right n (fun j => (c j : ℝ)) (1 / 2) i) * basis n i u := by
      apply Finset.sum_congr rfl
      intro i hi
      have ile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [rightInteger, right_midpoint_edge n i ile, interpolation_eq, right]
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      unfold curve
      rw [← basis_representation, ← basis_representation, right_identity]
      congr 2
      ring

/-- A path digit is represented by true for a right child. -/
def restrictInteger (n : ℕ) (c : ℕ → ℤ) : List Bool → ℕ → ℤ
  | [] => c
  | b :: rest => restrictInteger n (if b then rightInteger n c else leftInteger n c) rest

noncomputable def chart : List Bool → ℝ → ℝ
  | [], u => u
  | b :: rest, u => ((if b then 1 else 0) + chart rest u) / 2

theorem restrict_integer_identity (n : ℕ) (c : ℕ → ℤ) (p : List Bool) (u : ℝ) :
    curve n (fun i => restrictInteger n c p i) u =
      ((2 : ℝ) ^ n) ^ p.length * curve n (fun i => c i) (chart p u) := by
  induction p generalizing c with
  | nil => simp [restrictInteger, chart]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [restrictInteger, Bool.false_eq_true, ite_false, ih,
        left_integer_identity, chart, zero_add, List.length_cons, pow_succ, mul_assoc]
    | true =>
      simp only [restrictInteger, ite_true, ih, right_integer_identity,
        chart, List.length_cons, pow_succ, mul_assoc]

theorem pathIndex_add (p : List Bool) (a b : ℕ) :
    DyadicReplay.pathIndex (a + b) p = a * 2 ^ p.length + DyadicReplay.pathIndex b p := by
  induction p generalizing a b with
  | nil => simp [DyadicReplay.pathIndex]
  | cons d p ih =>
    simp only [DyadicReplay.pathIndex, List.length_cons, pow_succ]
    rw [show 2 * (a + b) + (if d then 1 else 0) = 2 * a + (2 * b + (if d then 1 else 0)) by
      ring, ih]
    ac_rfl

theorem chart_index (p : List Bool) (u : ℝ) :
    chart p u = ((DyadicReplay.pathIndex 0 p : ℝ) + u) / (2 : ℝ) ^ p.length := by
  induction p with
  | nil => simp [chart, DyadicReplay.pathIndex]
  | cons d ds ih =>
    cases d with
    | false =>
      simp only [chart, Bool.false_eq_true, ite_false, DyadicReplay.pathIndex, mul_zero, zero_add, ih,
        List.length_cons, pow_succ, div_div]
    | true =>
      simp only [chart, ite_true, DyadicReplay.pathIndex, mul_zero, zero_add, ih,
        List.length_cons, pow_succ]
      rw [show DyadicReplay.pathIndex 1 ds = 2 ^ ds.length + DyadicReplay.pathIndex 0 ds by
        simpa using pathIndex_add ds 1 0]
      push_cast
      field_simp
      ring

theorem tensor_transpose (m n : ℕ) (c : ℕ → ℕ → ℝ) (u v : ℝ) :
    tensor m n c u v = tensor n m (fun j i => c i j) v u := by
  simp only [tensor, curve, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

theorem restrict_effect (m n : ℕ) (c : ℕ → ℕ → ℤ) (p : List Bool) (u v : ℝ) :
    tensor m n (fun i j => restrictInteger m (fun k => c k j) p i) u v =
      ((2 : ℝ) ^ m) ^ p.length * tensor m n (fun i j => c i j) (chart p u) v := by
  unfold tensor
  unfold curve
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change curve m (fun i => restrictInteger m (fun k => c k j) p i) u * basis n j v =
    ((2 : ℝ) ^ m) ^ p.length * (curve m (fun i => c i j) (chart p u) * basis n j v)
  rw [restrict_integer_identity]
  ring

theorem restrict_nuisance (m n : ℕ) (c : ℕ → ℕ → ℤ) (p : List Bool) (u v : ℝ) :
    tensor m n (fun i j => restrictInteger n (c i) p j) u v =
      ((2 : ℝ) ^ n) ^ p.length * tensor m n (fun i j => c i j) u (chart p v) := by
  rw [tensor_transpose m n, tensor_transpose m n (fun i j => (c i j : ℝ))]
  exact restrict_effect n m (fun j i => c i j) p v u

/-- Structural effect boundaries are exactly the paths whose digits never
turn inward. The Python sign test only omits the outermost two corners. -/
theorem finite_boundary_requires_check (p : List Bool) {s : ℝ}
    (lo : 0 < s) (hi : s < 1) :
    (s = ((DyadicReplay.segment p).1 : ℝ) → true ∈ p) ∧
    (s = ((DyadicReplay.segment p).2 : ℝ) → false ∈ p) := by
  have leftmost : ∀ path : List Bool, true ∉ path → DyadicReplay.pathIndex 0 path = 0 := by
    intro path
    induction path with
    | nil => simp [DyadicReplay.pathIndex]
    | cons b rest ih =>
      cases b <;> simp [DyadicReplay.pathIndex] <;> exact ih
  have rightmost : ∀ path : List Bool, false ∉ path →
      DyadicReplay.pathIndex 0 path + 1 = 2 ^ path.length := by
    intro path
    induction path with
    | nil => simp [DyadicReplay.pathIndex]
    | cons b rest ih =>
      cases b with
      | false => simp
      | true =>
        intro notMem
        have h := ih (by simpa using notMem)
        simp only [DyadicReplay.pathIndex, mul_zero, ite_true, zero_add, List.length_cons, pow_succ]
        rw [show (1 : ℕ) = 1 + 0 by simp, pathIndex_add]
        omega
  constructor
  · intro atEdge
    by_contra absent
    rw [atEdge] at lo
    simp [DyadicReplay.segment, leftmost p absent] at lo
  · intro atEdge
    by_contra absent
    rw [atEdge] at hi
    have h : (DyadicReplay.segment p).2 = 1 := by
      have idx := rightmost p absent
      unfold DyadicReplay.segment
      dsimp only
      rw [idx, Nat.cast_pow]
      exact div_self (by positivity)
    simp [h] at hi

/-- Local coordinates cover the whole decoded cell, including boundaries. -/
theorem chart_surjective (p : List Bool) {x : ℝ}
    (hx : x ∈ Set.Icc ((DyadicReplay.segment p).1 : ℝ) ((DyadicReplay.segment p).2 : ℝ)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, chart p u = x := by
  let den : ℝ := 2 ^ p.length
  let idx : ℝ := DyadicReplay.pathIndex 0 p
  have hp : 0 < den := by dsimp [den]; positivity
  have h₀ : idx / den ≤ x := by
    simpa [DyadicReplay.segment, idx, den, Rat.cast_pow] using hx.1
  have h₁ : x ≤ (idx + 1) / den := by
    simpa [DyadicReplay.segment, idx, den, Rat.cast_pow] using hx.2
  refine ⟨x * den - idx,
    ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mp h₀), ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ hp).mp h₁]
  · rw [chart_index]
    change (idx + (x * den - idx)) / den = x
    rw [show idx + (x * den - idx) = x * den by ring]
    exact mul_div_cancel_right₀ _ hp.ne'

/-- A comparison with positive cleared controls on a whole cell is strictly
positive throughout its finite interior. The single corners are checked
when the corresponding boundary can be a finite effect. -/
theorem exclude_from_mask (m : ℕ) (c : ℕ → ℤ) (p : List Bool)
    {x : ℝ} (hx : x ∈ Set.Icc ((DyadicReplay.segment p).1 : ℝ)
      ((DyadicReplay.segment p).2 : ℝ))
    (nonnegative : ∀ i ≤ m, 0 ≤ restrictInteger m c p i)
    (positive : ∃ i ≤ m, 0 < restrictInteger m c p i)
    (finite : 0 < x ∧ x < 1)
    (left : true ∈ p → 0 < restrictInteger m c p 0)
    (right : false ∈ p → 0 < restrictInteger m c p m) :
    0 < curve m (fun i => c i) x := by
  have corners := finite_boundary_requires_check p finite.1 finite.2
  obtain ⟨u, hu, rfl⟩ := chart_surjective p hx
  have localPositive : 0 < curve m (fun i => restrictInteger m c p i) u := by
    rcases eq_or_lt_of_le hu.1 with hu₀ | hu₀
    · subst u
      rw [curve_zero]
      exact_mod_cast (left (corners.1 (by simp [chart_index, DyadicReplay.segment, Rat.cast_pow])))
    rcases eq_or_lt_of_le hu.2 with hu₁ | hu₁
    · subst u
      rw [curve_one]
      exact_mod_cast (right (corners.2 (by simp [chart_index, DyadicReplay.segment, Rat.cast_pow])))
    obtain ⟨i, hi, ci⟩ := positive
    apply Finset.sum_pos'
    · intro j hj
      have hj' := nonnegative j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have cj : (0 : ℝ) ≤ (restrictInteger m c p j : ℝ) := by exact_mod_cast hj'
      exact mul_nonneg cj (basis_nonnegative m j hu.1 hu.2)
    · have ci' : (0 : ℝ) < (restrictInteger m c p i : ℝ) := by exact_mod_cast ci
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi),
        mul_pos ci' (basis_positive m i hi hu₀ hu₁)⟩
  rw [restrict_integer_identity] at localPositive
  exact pos_of_mul_pos_right localPositive (by positivity)

/-- The two integer subdivision loops preserve the strict sign of the
original tensor at every point in the certified rectangle. -/
theorem restricted_tensor_negative (m n : ℕ) (c : ℕ → ℕ → ℤ)
    (p r : List Bool) (u v : ℝ)
    (negative : tensor m n (fun i j =>
      restrictInteger n (fun k => restrictInteger m (fun t => c t k) p i) r j) u v < 0) :
    tensor m n (fun i j => c i j) (chart p u) (chart r v) < 0 := by
  rw [restrict_nuisance, restrict_effect] at negative
  have a : 0 < ((2 : ℝ) ^ n) ^ r.length := by positivity
  have b : 0 < ((2 : ℝ) ^ m) ^ p.length := by positivity
  exact neg_of_mul_neg_right (neg_of_mul_neg_right negative a.le) b.le

end ExactCIs.Production.BernsteinRestriction
