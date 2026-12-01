/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chey Loveday
-/
import ExactCIs.FNCH.Mode
import ExactCIs.FNCH.Moments

/-! Audit entry point for the exact FNCH mode and moment contracts. -/

#print axioms ExactCIs.FNCH.Mode.mem_support_iff
#print axioms ExactCIs.FNCH.Mode.singleton_support
#print axioms ExactCIs.FNCH.Mode.one_step_support
#print axioms ExactCIs.FNCH.Mode.ratio_strict_decrease
#print axioms ExactCIs.FNCH.Mode.weight_succ_eq
#print axioms ExactCIs.FNCH.Mode.weight_strict_logConcave
#print axioms ExactCIs.FNCH.Mode.log_ratio_eq
#print axioms ExactCIs.FNCH.Mode.log_ratio_pos_iff
#print axioms ExactCIs.FNCH.Mode.exists_firstCrossing
#print axioms ExactCIs.FNCH.Mode.exists_unimodal
#print axioms ExactCIs.FNCH.Mode.exists_mode
#print axioms ExactCIs.FNCH.Mode.weight_succ_eq_iff_ratio_eq_one
#print axioms ExactCIs.FNCH.Moments.mean_eq_weighted_sum
#print axioms ExactCIs.FNCH.Moments.weight_eq_exponential
#print axioms ExactCIs.FNCH.Moments.hasDerivAt_fnchMean
