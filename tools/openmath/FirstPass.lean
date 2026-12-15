import ExactCIs.Production.ExactObjective
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Concrete proof obligations from the first HULL in
`tests/references/unconditional/production_trace_v1.json`.
The comparison polynomials here use the compact chart for the six outcomes of
the (1, 2) row totals. The connection to the generic Fisher ordering, and the
composition over every cell and anchor, are the next steps in the handoff.
-/

namespace ExactCIs.Handoff

open Production Production.ExactObjective
open scoped BigOperators

def path (bits : String) : List Bool := bits.toList.map (· == '1')

-- BEGIN installed fixture
def effectPaths : List (List Bool) :=
  ["000", "0010", "00110000", "001100010", "00110001100", "00110001101",
    "0011000111", "0011001", "001101", "00111", "01", "1"].map path
def selectedCell : List Bool := path "00110001100"
def nuisanceCover : List (List Bool) := ["00", "010", "0110", "0111", "1"].map path
def sideNumerator : ℤ := 3602879701896397
def sideDenominator : ℤ := 72057594037927936
def finiteAnchors : List ℚ := [199 / 1024, 25 / 128, 13 / 64, 7 / 32, 1 / 4, 1 / 2]
def outerOdds : ℚ := 397 / 1651
def innerOdds : ℚ := 199 / 825
def returnedLower : ℚ := 8663496315280857 / 36028797018963968
def endpointExcess : ℚ := 1 / 1000
-- END installed fixture

theorem effectPartitionCloses :
    DyadicReplay.cursorAccepts 0 1 (effectPaths.map DyadicReplay.segment) = true := by decide +kernel

theorem nuisanceCoverCloses :
    DyadicReplay.cursorAccepts 0 1 (nuisanceCover.map DyadicReplay.segment) = true := by decide +kernel

theorem omittedNuisanceLeafFails :
    DyadicReplay.cursorAccepts 0 1
      ((nuisanceCover.erase (path "0110")).map DyadicReplay.segment) = false := by decide +kernel

theorem selectedCellBounds :
    DyadicReplay.segment selectedCell = (99 / 512, 397 / 2048) := by decide +kernel

/-- The full-chart controls with the selected cell's greater-tail upper mask. -/
def rootControl : ℕ → ℕ → ℤ
  | 0, 0 => -9 * sideNumerator
  | 0, 1 => -6 * sideNumerator
  | 0, 2 => -3 * sideNumerator
  | 1, 1 => 3 * (sideDenominator - sideNumerator)
  | 1, 2 => -6 * sideNumerator
  | 1, 3 => -9 * sideNumerator
  | _, _ => 0

def excluded (xy : ℕ × ℕ) : Bool := xy != (1, 0)

/-- Each expression is candidate tail numerator times observed total minus
observed tail numerator times candidate total, in compact coordinates. -/
def greaterDifference (s : ℝ) : ℕ × ℕ → ℝ
  | (0, 0) => 2 * (1 - s) ^ 2
  | (0, 1) => (2 - s) * (2 * (1 - s))
  | (0, 2) => (1 + s) * (2 * (1 - s))
  | (1, 1) => 3 * s * (1 - s)
  | (1, 2) => 2 * s * (1 - s)
  | _ => 0

private theorem excludedPositive {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∀ xy ∈ Finset.range 2 ×ˢ Finset.range 3,
      excluded xy = true → 0 < greaterDifference s xy := by
  rintro ⟨x, y⟩ hx hy
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hx
  have x_lt := Finset.mem_range.mp hx
  have y_lt := Finset.mem_range.mp hz
  have hsub : 0 < 1 - s := sub_pos.mpr hs'
  have htwo : 0 < 2 - s := by linarith
  interval_cases x <;> interval_cases y
  all_goals simp [excluded] at hy
  all_goals simp only [greaterDifference]
  all_goals positivity

private theorem controlLayout (i j : ℕ) :
    let w := fun x y => (if excluded (x, y) = false
      then (sideDenominator : ℝ) - (sideNumerator : ℝ) else -(sideNumerator : ℝ)) *
        (Nat.choose 1 x : ℝ) * (Nat.choose 2 y : ℝ)
    (rootControl i j : ℝ) =
      (diagonal 2 w i j * (9 / (Nat.choose 3 j : ℝ))) * (1 / (Nat.choose 1 i : ℝ)) := by
  dsimp only
  by_cases hi : i < 2
  · by_cases hj : j < 4
    · interval_cases i <;> interval_cases j <;>
        norm_num [rootControl, excluded, diagonal, sideNumerator, sideDenominator, Nat.choose]
    · have hz : 3 < j := by omega
      have a : rootControl i j = 0 := by
        rcases j with _ | j
        · omega
        rcases j with _ | j
        · omega
        rcases j with _ | j
        · omega
        rcases j with _ | j
        · omega
        interval_cases i <;> rfl
      simp [a, Nat.choose_eq_zero_of_lt hz]
  · have hz : 1 < i := by omega
    have a : rootControl i j = 0 := by
      rcases i with _ | i
      · omega
      rcases i with _ | i
      · omega
      rfl
    simp [a, Nat.choose_eq_zero_of_lt hz]

private def restricted (r : List Bool) (i j : ℕ) : ℤ :=
  BernsteinRestriction.restrictInteger 3
    (fun t => BernsteinRestriction.restrictInteger 1 (fun u => rootControl u t)
      selectedCell i) r j

private theorem leafSigns (r : List Bool) (hr : r ∈ nuisanceCover) :
    (∀ i : Fin 2, ∀ j : Fin 4, restricted r i j ≤ 0) ∧
      restricted r 0 0 < 0 ∧ restricted r 0 3 < 0 ∧
      restricted r 1 0 < 0 ∧ restricted r 1 3 < 0 := by
  simp only [nuisanceCover, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A fully instantiated nuisance rejection for one effect cell, including its
shared dyadic endpoints. The event below uses the six concrete comparisons. -/
theorem selectedGreaterCellRejects {s : ℝ}
    (inside : s ∈ Set.Icc ((DyadicReplay.segment selectedCell).1 : ℝ)
      ((DyadicReplay.segment selectedCell).2 : ℝ)) (finite : 0 < s ∧ s < 1) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1,
      (∑ xy ∈ (Finset.range 2 ×ˢ Finset.range 3).filter
        (fun xy => greaterDifference s xy ≤ 0), compactNumerator 1 2 s q xy) /
          compactDenominator s q < (sideNumerator : ℝ) / (sideDenominator : ℝ) := by
  have negative : ∀ r ∈ nuisanceCover,
      (∀ i ≤ 1, ∀ j ≤ 3, restricted r i j ≤ 0) ∧
      (∃ i ≤ 1, restricted r i 0 < 0) ∧ (∃ i ≤ 1, restricted r i 3 < 0) ∧
      (true ∈ selectedCell → restricted r 0 0 < 0 ∧ restricted r 0 3 < 0) ∧
      (false ∈ selectedCell → restricted r 1 0 < 0 ∧ restricted r 1 3 < 0) := by
    intro r hr
    obtain ⟨nonpos, h00, h03, h10, h13⟩ := leafSigns r hr
    exact ⟨fun i hi j hj => nonpos ⟨i, by omega⟩ ⟨j, by omega⟩,
      ⟨0, by decide, h00⟩, ⟨0, by decide, h03⟩,
      fun _ => ⟨h00, h03⟩, fun _ => ⟨h10, h13⟩⟩
  simpa only [pow_one] using
    upper_mask_cell_rejection 1 2 rootControl selectedCell nuisanceCover
      nuisanceCoverCloses inside finite negative excluded (greaterDifference s)
      (sideNumerator : ℝ) (sideDenominator : ℝ) 1 9
      (by norm_num [sideDenominator]) (by norm_num) (by norm_num)
      (excludedPositive finite.1 finite.2) controlLayout

def nuisanceWitness : ℚ := 55 / 129

/-- One rational nuisance value supplies a greater-tail threshold witness at
every finite anchor for the singleton compact event. -/
theorem greaterAnchorWitness :
    ∀ s ∈ finiteAnchors, let q := nuisanceWitness
      (sideNumerator : ℚ) / (sideDenominator : ℚ) * ((1 - s) * (1 - q) + s * q) ≤
        s * q * (1 - q)^2 := by
  intro s hs
  simp only [finiteAnchors, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [nuisanceWitness, sideNumerator, sideDenominator]

/-- Exact rational checks on the recorded lower binary64 value. -/
theorem roundedLowerFence :
    returnedLower ≤ outerOdds ∧ |returnedLower - innerOdds| ≤ endpointExcess := by
  norm_num [returnedLower, outerOdds, innerOdds, endpointExcess]

end ExactCIs.Handoff

#print axioms ExactCIs.Handoff.effectPartitionCloses
#print axioms ExactCIs.Handoff.nuisanceCoverCloses
#print axioms ExactCIs.Handoff.selectedCellBounds
#print axioms ExactCIs.Handoff.omittedNuisanceLeafFails
#print axioms ExactCIs.Handoff.selectedGreaterCellRejects
#print axioms ExactCIs.Handoff.greaterAnchorWitness
#print axioms ExactCIs.Handoff.roundedLowerFence
