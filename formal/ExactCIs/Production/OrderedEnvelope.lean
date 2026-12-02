import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real bounds for the ordered conditional envelope and strict rejection.
The caller must justify the probability bounds and the rounded tie threshold
before using the membership lemma. -/

namespace ExactCIs.Production.OrderedEnvelope

open scoped BigOperators

theorem log_mass_envelope {z d t h : ℝ} (ht : |t| ≤ h) :
    z - |d| * h ≤ z + d * t ∧ z + d * t ≤ z + |d| * h := by
  have hprod : |d * t| ≤ |d| * h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg d)
  obtain ⟨lo, hi⟩ := abs_le.mp hprod
  constructor <;> linarith

theorem mass_quotient_upper {m M T L : ℝ} (hm : 0 ≤ m) (hh : m ≤ M)
    (hl : 0 < L) (hT : L ≤ T) : m / T ≤ M / L := by
  exact div_le_div_of_nonneg_left hm hl hT |>.trans (div_le_div_of_nonneg_right hh hl.le)

theorem blaker_rank_bounds {a b al bl ah bh : ℝ}
    (hla : al ≤ a) (hlb : bl ≤ b) (hha : a ≤ ah) (hhb : b ≤ bh) :
    min al bl ≤ min a b ∧ min a b ≤ min ah bh :=
  ⟨min_le_min hla hlb, min_le_min hha hhb⟩

theorem ranked_sum_upper {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p hi r lo : ι → ℝ) (threshold upper : ℝ)
    (hT : threshold ≤ upper) (hp : ∀ i ∈ S, p i ≤ hi i)
    (hn : ∀ i ∈ S, 0 ≤ hi i) (hr : ∀ i ∈ S, lo i ≤ r i) :
    ∑ i ∈ S.filter (fun i => r i ≤ threshold), p i ≤
      ∑ i ∈ S.filter (fun i => lo i ≤ upper), hi i := by
  classical
  calc
    _ ≤ ∑ i ∈ S.filter (fun i => r i ≤ threshold), hi i :=
      Finset.sum_le_sum fun i hi' => hp i (Finset.mem_filter.mp hi').1
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi'
        obtain ⟨hS, hR⟩ := Finset.mem_filter.mp hi'
        exact Finset.mem_filter.mpr ⟨hS, (hr i hS).trans (hR.trans hT)⟩
      · intro i hi' _
        exact hn i (Finset.mem_filter.mp hi').1

theorem strict_upper_prunes {p bound alpha : ℝ} (hp : p ≤ bound)
    (h : bound < alpha) : ¬ alpha ≤ p :=
  not_le_of_gt (lt_of_le_of_lt hp h)

/-! The frontier moves inward only across a rejected closed region. A
successful point evaluation changes the anchor and leaves this invariant alone. -/

def upperFrontier (p : ℝ → ℝ) (alpha frontier : ℝ) : Prop :=
  ∀ t, frontier < t → p t < alpha

def lowerFrontier (p : ℝ → ℝ) (alpha frontier : ℝ) : Prop :=
  ∀ t, t < frontier → p t < alpha

theorem reduce_upper_frontier {p : ℝ → ℝ} {alpha new old : ℝ}
    (outer : upperFrontier p alpha old) (reject : ∀ t ∈ Set.Icc new old, p t < alpha) :
    upperFrontier p alpha new := by
  intro t ht
  by_cases h : old < t
  · exact outer t h
  · exact reject t ⟨ht.le, le_of_not_gt h⟩

theorem reduce_lower_frontier {p : ℝ → ℝ} {alpha new old : ℝ}
    (outer : lowerFrontier p alpha old) (reject : ∀ t ∈ Set.Icc old new, p t < alpha) :
    lowerFrontier p alpha new := by
  intro t ht
  by_cases h : t < old
  · exact outer t h
  · exact reject t ⟨le_of_not_gt h, ht.le⟩

theorem frontiers_enclose {p : ℝ → ℝ} {alpha lower upper : ℝ}
    (lo : lowerFrontier p alpha lower) (hi : upperFrontier p alpha upper) :
    {t | alpha ≤ p t} ⊆ Set.Icc lower upper := by
  intro t ht
  exact ⟨le_of_not_gt (fun h => not_lt_of_ge ht (lo t h)),
    le_of_not_gt (fun h => not_lt_of_ge ht (hi t h))⟩

/-- If an extreme atom dominates the mass, both MinLike and Blaker
rank it above every nonextreme observation. Tests check the binary64 tie
threshold against this strict rank separation. -/
theorem dominant_rank_separation {tail atom observed κ : ℝ}
    (κ_nonnegative : 0 ≤ κ)
    (rank : observed ≤ tail) (gap : κ * tail < atom) :
    κ * observed < atom :=
  (mul_le_mul_of_nonneg_left rank κ_nonnegative).trans_lt gap

theorem rejected_without_dominant_atom {ι : Type*} [DecidableEq ι]
    (space : Finset ι) (mass rank : ι → ℝ) (extreme : ι) (threshold alpha : ℝ)
    (hMass : ∀ i ∈ space, 0 ≤ mass i) (exclude : threshold < rank extreme)
    (smallTail : (∑ i ∈ space.erase extreme, mass i) < alpha) :
    (∑ i ∈ space.filter (fun i => rank i ≤ threshold), mass i) < alpha := by
  refine lt_of_le_of_lt ?_ smallTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨?_, hm⟩
    rintro rfl
    exact (not_le_of_gt exclude) hr
  · intro i hi _
    exact hMass i (Finset.mem_of_mem_erase hi)

/-- A set of far-tail weights whose adjacent ratio points towards the
extreme atom has each nonextreme atom bounded by one ratio times the top. -/
theorem steps_dominate {weight : ℕ → ℝ} {r : ℝ} (r₀ : 0 ≤ r) (r₁ : r ≤ 1)
    (nonnegative : ∀ i, 0 ≤ weight i) {i top : ℕ}
    (steps : ∀ j, j < top → weight j ≤ r * weight (j + 1))
    (lt : i < top) : weight i ≤ r * weight top := by
  have monotone : ∀ j < top, weight j ≤ weight (j + 1) := by
    intro j hj
    exact (steps j hj).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr r₁) (nonnegative (j + 1))])
  have toTop : weight (i + 1) ≤ weight top := by
    have advance : ∀ k, i + 1 ≤ k → k ≤ top → weight (i + 1) ≤ weight k := by
      intro k hk
      induction hk with
      | refl => intro _; exact le_rfl
      | @step k _ ih =>
        intro h
        exact (ih (Nat.le_of_succ_le h)).trans (monotone k (Nat.lt_of_succ_le h))
    exact advance top lt le_rfl
  exact (steps i lt).trans (mul_le_mul_of_nonneg_left toTop r₀)

/-- The exact bound used to justify the initial frontier at log-OR 740.
Under the count guard an adjacent coefficient ratio is at most 4e24,
and the support cap bounds the number of nonextreme atoms. -/
theorem far_tail_ratio {t scale : ℝ} (ht : 740 ≤ t) (hscale : scale ≤ 4 * 10 ^ 24) :
    scale * Real.exp (-t) ≤ 1 / 10 ^ 24 := by
  have base : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have power : (10 : ℝ) ^ (60 : ℕ) ≤ Real.exp t := by
    calc
      _ ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (740 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (Real.exp 1) ^ (740 : ℕ) := pow_le_pow_left₀ (by norm_num) base _
      _ = Real.exp 740 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr ht
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  exact hscale.trans (by
    have h := mul_le_mul_of_nonneg_left power (by norm_num : 0 ≤ (1 : ℝ) / 10 ^ 24)
    exact (show (4 : ℝ) * 10 ^ 24 ≤ (1 / 10 ^ 24) * 10 ^ (60 : ℕ) by norm_num).trans h)

/-- Both orientations of the adjacent FNCH ratio obey this bound:
the count factors are positive integers and each numerator is at most 2e12. -/
theorem adjacent_count_ratio {a b c d : ℕ}
    (ha : a ≤ 2 * 10 ^ 12) (hb : b ≤ 2 * 10 ^ 12)
    (hc : 0 < c) (hd : 0 < d) :
    ((a : ℝ) * b) / ((c : ℝ) * d) ≤ 4 * 10 ^ 24 := by
  have c₀ : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have d₀ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have den : 1 ≤ (c : ℝ) * d := by simpa using one_le_mul_of_one_le_of_one_le c₀ d₀
  have a₁ : (a : ℝ) ≤ 2 * 10 ^ 12 := by exact_mod_cast ha
  have b₁ : (b : ℝ) ≤ 2 * 10 ^ 12 := by exact_mod_cast hb
  have num := mul_le_mul a₁ b₁ (by positivity : 0 ≤ (b : ℝ)) (by norm_num)
  apply (div_le_iff₀ (by linarith : 0 < (c : ℝ) * d)).mpr
  calc
    _ ≤ 4 * 10 ^ 24 := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by norm_num) den

theorem far_tail_mass {weight : ℕ → ℝ} {top : ℕ}
    (size : top ≤ 1_000_000) (nonnegative : ∀ i, 0 ≤ weight i)
    (top_at_most_one : weight top ≤ 1)
    (steps : ∀ j, j < top → weight j ≤ (1 / 10 ^ 24) * weight (j + 1)) :
    (∑ j ∈ Finset.range top, weight j) ≤ (1 : ℝ) / 10 ^ 18 := by
  have cap : (top : ℝ) ≤ 1_000_000 := by exact_mod_cast size
  calc
    _ ≤ ∑ _j ∈ Finset.range top, (1 : ℝ) / 10 ^ 24 := by
      apply Finset.sum_le_sum
      intro j hj
      have one : (1 : ℝ) / 10 ^ 24 ≤ 1 := by norm_num
      have nonneg : 0 ≤ (1 : ℝ) / 10 ^ 24 := by norm_num
      exact (steps_dominate nonneg one nonnegative steps (Finset.mem_range.mp hj)).trans
        (by simpa using mul_le_mul_of_nonneg_left top_at_most_one nonneg)
    _ = top * ((1 : ℝ) / 10 ^ 24) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      calc
        _ ≤ (1_000_000 : ℝ) * (1 / 10 ^ 24) :=
          mul_le_mul_of_nonneg_right cap (by norm_num)
        _ = _ := by norm_num

/-- Close real rank bounds eventually select the inclusive mask exactly.
Only strictly excluded atoms need a positive local separation. -/
theorem mask_when_close {ι : Type*} (space : Finset ι) (rank lower : ι → ℝ)
    (threshold upper err : ℝ)
    (outerThreshold : threshold ≤ upper) (thresholdClose : upper ≤ threshold + err)
    (outerRanks : ∀ i ∈ space, lower i ≤ rank i)
    (ranksClose : ∀ i ∈ space, rank i - err ≤ lower i)
    (gap : ∀ i ∈ space, threshold < rank i → 2 * err < rank i - threshold) :
    space.filter (fun i => lower i ≤ upper) = space.filter (fun i => rank i ≤ threshold) := by
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, le_of_not_gt (fun hRank => ?_)⟩
    linarith [gap i hi hRank, ranksClose i hi]
  · rintro ⟨hi, h⟩
    exact ⟨hi, (outerRanks i hi).trans (h.trans outerThreshold)⟩

end ExactCIs.Production.OrderedEnvelope
