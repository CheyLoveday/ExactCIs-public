import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

end ExactCIs.Production.OrderedEnvelope
