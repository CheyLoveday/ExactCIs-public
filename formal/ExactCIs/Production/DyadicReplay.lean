import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Closed intervals may share their endpoints. Scientific rejection applies at
every owned finite point. The effect endpoints are checked separately. -/

namespace ExactCIs.Production.DyadicReplay

open Set

abbrev Interval := ℚ × ℚ

def cursorAccepts (cursor stop : ℚ) : List Interval → Bool
  | [] => decide (cursor = stop)
  | (lo, hi) :: rest => decide (lo = cursor) && cursorAccepts hi stop rest

inductive Chain : ℚ → ℚ → List Interval → Prop
  | nil (a : ℚ) : Chain a a []
  | cons {a b z : ℚ} {rest : List Interval} :
      a ≤ b → Chain b z rest → Chain a z ((a, b) :: rest)

theorem cursor_checked {start stop : ℚ} {xs : List Interval}
    (width : ∀ i ∈ xs, i.1 ≤ i.2) (ok : cursorAccepts start stop xs = true) :
    Chain start stop xs := by
  induction xs generalizing start with
  | nil =>
    have h : start = stop := by simpa [cursorAccepts] using ok
    rw [h]
    exact .nil _
  | cons node rest ih =>
    rcases node with ⟨lo, hi⟩
    have h : lo = start ∧ cursorAccepts hi stop rest = true := by
      simpa [cursorAccepts] using ok
    rw [← h.1]
    apply Chain.cons (width (lo, hi) (by simp))
    exact ih (fun i hi' => width i (by simp [hi'])) h.2

theorem chain_ordered {a b : ℚ} {xs : List Interval} (c : Chain a b xs) :
    a ≤ b := by
  induction c with
  | nil => exact le_rfl
  | cons h _ ih => exact h.trans ih

theorem chain_bounds {a b : ℚ} {xs : List Interval} (c : Chain a b xs)
    (i : Interval) (hi : i ∈ xs) : a ≤ i.1 ∧ i.2 ≤ b := by
  induction c with
  | nil => simp at hi
  | @cons lo mid top rest h chain ih =>
    rcases List.mem_cons.mp hi with rfl | inside
    · exact ⟨le_rfl, chain_ordered chain⟩
    · exact ⟨h.trans (ih inside).1, (ih inside).2⟩

theorem chain_width {a b : ℚ} {xs : List Interval} (c : Chain a b xs)
    (i : Interval) (hi : i ∈ xs) : i.1 ≤ i.2 := by
  induction c with
  | nil => simp at hi
  | cons w _ ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact w
    · exact ih h

theorem chain_pairwise {a b : ℚ} {xs : List Interval} (c : Chain a b xs) :
    xs.Pairwise (fun i j => i.2 ≤ j.1) := by
  induction c with
  | nil => exact .nil
  | cons _ c ih => exact .cons (fun j hj => (chain_bounds c j hj).1) ih

theorem chain_covers {a b : ℚ} {xs : List Interval} (c : Chain a b xs)
    {s : ℝ} (left : (a : ℝ) ≤ s) (right : s ≤ (b : ℝ)) (hne : xs ≠ []) :
    ∃ i ∈ xs, s ∈ Icc (i.1 : ℝ) (i.2 : ℝ) := by
  induction c with
  | nil => exact False.elim (hne rfl)
  | @cons lo mid top rest _ chain ih =>
    by_cases hs : s ≤ (mid : ℝ)
    · exact ⟨(lo, mid), List.mem_cons_self .., ⟨left, hs⟩⟩
    · have rest_nonempty : rest ≠ [] := by
        rintro rfl
        cases chain
        exact hs right
      obtain ⟨i, hi, hm⟩ := ih (le_of_lt (lt_of_not_ge hs)) right rest_nonempty
      exact ⟨i, List.mem_cons_of_mem _ hi, hm⟩

/-- The integer accumulated by binary path decoding, starting at prefix n. -/
def pathIndex (n : ℕ) : List Bool → ℕ
  | [] => n
  | b :: bs => pathIndex (2 * n + if b then 1 else 0) bs

theorem pathIndex_bound (p : List Bool) (n : ℕ) :
    pathIndex n p + 1 ≤ (n + 1) * 2 ^ p.length := by
  induction p generalizing n with
  | nil => simp [pathIndex]
  | cons b bs ih =>
    have bit : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
    simp only [pathIndex, List.length_cons, pow_succ]
    refine (ih _).trans ?_
    calc
      _ ≤ ((n + 1) * 2) * 2 ^ bs.length :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl

def segment (p : List Bool) : Interval :=
  ((pathIndex 0 p : ℚ) / (2 : ℚ) ^ p.length,
   (pathIndex 0 p + 1 : ℕ) / (2 : ℚ) ^ p.length)

theorem segment_width (p : List Bool) : (segment p).1 < (segment p).2 := by
  unfold segment
  dsimp only
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast Nat.lt_succ_self (pathIndex 0 p)

theorem path_partition_covers (paths : List (List Bool))
    (ok : cursorAccepts 0 1 (paths.map segment) = true)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ paths, s ∈ Icc ((segment p).1 : ℝ) ((segment p).2 : ℝ) := by
  have c : Chain 0 1 (paths.map segment) := cursor_checked (by
      intro i hi
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
      exact (segment_width p).le) ok
  have hne : paths.map segment ≠ [] := by
    intro he
    rw [he] at ok
    simp [cursorAccepts] at ok
  obtain ⟨i, hi, hmem⟩ := chain_covers c (by simpa using hs.1) (by simpa using hs.2) hne
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  exact ⟨p, hp, hmem⟩

/-- Filtering the rejected cells preserves the first retained lower edge.
Every retained interval lies above that edge. -/
theorem first_lower {a b : ℚ} {xs : List Interval} (c : Chain a b xs)
    (keep : Interval → Bool) {first : Interval} {rest : List Interval}
    (selected : xs.filter keep = first :: rest)
    (i : Interval) (hi : i ∈ xs.filter keep) : first.1 ≤ i.1 := by
  have pair := (chain_pairwise c).filter keep
  rw [selected] at pair hi
  rcases List.mem_cons.mp hi with rfl | ht
  · exact le_rfl
  · have h := (List.pairwise_cons.mp pair).1 i ht
    have fw : first.1 ≤ first.2 := by
      have hm : first ∈ xs.filter keep := by simp [selected]
      exact chain_width c first (List.mem_filter.mp hm).1
    exact fw.trans h

/-- Filtering the rejected cells preserves the final retained upper edge.
Every retained interval lies below that edge. -/
theorem last_upper {a b : ℚ} {xs : List Interval} (c : Chain a b xs)
    (keep : Interval → Bool) {last : Interval} {rest : List Interval}
    (selected : xs.filter keep = rest ++ [last])
    (i : Interval) (hi : i ∈ xs.filter keep) : i.2 ≤ last.2 := by
  have pair := (chain_pairwise c).filter keep
  have hm : last ∈ xs.filter keep := by simp [selected]
  have lw := chain_width c last (List.mem_filter.mp hm).1
  rw [selected] at pair hi
  rcases List.mem_append.mp hi with ht | hl
  · exact ((List.pairwise_append.mp pair).2.2 i ht last (by simp)).trans lw
  · have he : i = last := List.mem_singleton.mp hl
    rw [he]

def outerSet (anchors : Set ℝ) (paths : List (List Bool))
    (reject : List Bool → Bool) : Set ℝ :=
  anchors ∪ {s | ∃ p ∈ paths, reject p = false ∧
    s ∈ Icc ((segment p).1 : ℝ) ((segment p).2 : ℝ)}

/-- Accepted structural points are anchors. All other accepted effects are
covered by a retained effect interval, even when its boundary is shared. -/
theorem retained_sandwich {accepted anchors : Set ℝ} {paths : List (List Bool)}
    {reject : List Bool → Bool} (domain : accepted ⊆ Icc (0 : ℝ) 1)
    (partition : cursorAccepts 0 1 (paths.map segment) = true)
    (inside : anchors ⊆ accepted)
    (structural : ∀ s ∈ accepted, s = 0 ∨ s = 1 → s ∈ anchors)
    (sound : ∀ p ∈ paths, ∀ s ∈ Icc ((segment p).1 : ℝ) ((segment p).2 : ℝ),
      0 < s → s < 1 → reject p = true → s ∉ accepted) :
    anchors ⊆ accepted ∧ accepted ⊆ outerSet anchors paths reject := by
  refine ⟨inside, ?_⟩
  intro s ha
  have hs := domain ha
  by_cases h : s = 0 ∨ s = 1
  · exact Or.inl (structural s ha h)
  have positive : 0 < s := lt_of_le_of_ne hs.1 (fun eq => h (Or.inl eq.symm))
  have finite : s < 1 := lt_of_le_of_ne hs.2 (fun eq => h (Or.inr eq))
  obtain ⟨p, hp, covered⟩ := path_partition_covers paths partition hs
  have retained : reject p = false := by
    cases hb : reject p
    · rfl
    · exact False.elim (sound p hp s covered positive finite hb ha)
  exact Or.inr ⟨p, hp, retained, covered⟩

theorem empty_success {accepted anchors : Set ℝ} {paths : List (List Bool)}
    {reject : List Bool → Bool} (outer : accepted ⊆ outerSet anchors paths reject)
    (noAnchors : anchors = ∅) (allRejected : ∀ p ∈ paths, reject p = true) :
    accepted = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro s hs
  rcases outer hs with h | ⟨p, hp, retained, _⟩
  · simpa [noAnchors] using h
  · simp [allRejected p hp] at retained

theorem full_success {accepted : Set ℝ} (domain : accepted ⊆ Icc (0 : ℝ) 1)
    (allAccepted : Icc (0 : ℝ) 1 ⊆ accepted) : accepted = Icc (0 : ℝ) 1 :=
  Set.Subset.antisymm domain allAccepted

/-- Recording the checked inner and outer compact endpoints gives their
order around the infimum and supremum of the complete accepted set. -/
theorem sandwich_extrema {accepted inside outside : Set ℝ}
    (hin : inside ⊆ accepted) (hout : accepted ⊆ outside)
    (witness : inside.Nonempty) (compact : outside ⊆ Icc (0 : ℝ) 1)
    {li ui lo uo : ℝ}
    (hli : IsLeast inside li) (hui : IsGreatest inside ui)
    (hlo : IsLeast outside lo) (huo : IsGreatest outside uo) :
    lo ≤ sInf accepted ∧ sInf accepted ≤ li ∧ ui ≤ sSup accepted ∧ sSup accepted ≤ uo := by
  have an : accepted.Nonempty := witness.mono hin
  have ab : BddBelow accepted := ⟨0, fun _ hs => (compact (hout hs)).1⟩
  have aa : BddAbove accepted := ⟨1, fun _ hs => (compact (hout hs)).2⟩
  exact ⟨le_csInf an (fun _ hx => hlo.2 (hout hx)), csInf_le ab (hin hli.1),
    le_csSup aa (hin hui.1), csSup_le an (fun _ hx => huo.2 (hout hx))⟩

/-- Finite compact effects preserve the endpoint order when transported to OR. -/
theorem odds_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x) ≤ y / (1 - y) := by
  apply (div_le_div_iff₀ (sub_pos.mpr (hxy.trans_lt hy)) (sub_pos.mpr hy)).mpr
  linarith

/-- The upper and lower comparisons on the final binary64 rational
representatives already include rounding in the same endpoint budget. -/
theorem rounded_lower {outer ideal inner returned eps : ℝ}
    (ho : outer ≤ ideal) (hi : ideal ≤ inner) (outward : returned ≤ outer)
    (bound : |returned - inner| ≤ eps) :
    0 ≤ ideal - returned ∧ ideal - returned ≤ eps := by
  obtain ⟨lb, _⟩ := abs_le.mp bound
  constructor <;> linarith

theorem rounded_upper {outer ideal inner returned eps : ℝ}
    (ho : ideal ≤ outer) (hi : inner ≤ ideal) (outward : outer ≤ returned)
    (bound : |returned - inner| ≤ eps) :
    0 ≤ returned - ideal ∧ returned - ideal ≤ eps := by
  obtain ⟨_, ub⟩ := abs_le.mp bound
  constructor <;> linarith

end ExactCIs.Production.DyadicReplay
