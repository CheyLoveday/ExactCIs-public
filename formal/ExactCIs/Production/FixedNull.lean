import ExactCIs.Unconditional.SturmRootCount
import ExactCIs.Unconditional.SturmSequence
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact claims about the primitive pseudo-division loop and the closed
interval threshold test. The sign threshold includes equality. -/

namespace ExactCIs.Production.FixedNull

open Polynomial Set

theorem constant_mul_mod (k : ℚ) (p q : Polynomial ℚ) :
    (C k * p) % q = C k * (p % q) := by
  by_cases hk : k = 0
  · simp [hk]
  by_cases hq : q = 0
  · simp [hq]
  have congr : (C k * p) % q = (C k * (p % q)) % q := by
    apply mod_eq_of_dvd_sub
    refine ⟨C k * (p / q), ?_⟩
    rw [← mul_sub, EuclideanDomain.mod_eq_sub_mul_div]
    ring
  rw [congr, (mod_eq_self_iff hq).mpr ?_]
  rw [degree_mul, degree_C hk, zero_add]
  exact degree_mod_lt p hq

/-- The quotient subtracts the leading monomial. The exact scalar relation
remains valid after trimming trailing zero coefficients. -/
theorem cancellation_coefficient (p q : Polynomial ℚ) {l : ℕ}
    (h : q.natDegree ≤ l) (hl : l = p.natDegree) (hq : q ≠ 0) :
    (C (|q.leadingCoeff|) * p -
      C (|q.leadingCoeff| * p.leadingCoeff / q.leadingCoeff) * q *
        X ^ (l - q.natDegree)).coeff l = 0 := by
  rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega),
    Nat.sub_sub_self h, coeff_C_mul, hl, coeff_natDegree, coeff_natDegree]
  field_simp [leadingCoeff_ne_zero.mpr hq]
  ring

/-- A trace through the loop of positive leading-coefficient scaling and
positive content reduction in Python's pseudo-division. -/
inductive Eliminations (q : Polynomial ℚ) : Polynomial ℚ → Polynomial ℚ → Prop
  | done (r : Polynomial ℚ) : Eliminations q r r
  | step {before after out : Polynomial ℚ} {a b : ℚ} {quotient : Polynomial ℚ}
      (scale : 0 < a) (content : 0 < b)
      (reduced : C a * before - C b * after = q * quotient)
      (tail : Eliminations q after out) : Eliminations q before out

/-- The output after the terminal sign flip is a positive multiple of the
negative rational remainder. -/
theorem negative_remainder {p q r : Polynomial ℚ} (trace : Eliminations q p r)
    (hq : q ≠ 0) (degree : r.degree < q.degree) :
    ∃ k : ℚ, 0 < k ∧ -r = C k * (-(p % q)) := by
  induction trace with
  | done r =>
    exact ⟨1, by norm_num, by rw [(mod_eq_self_iff hq).mpr degree, map_one, one_mul]⟩
  | @step before after out a b quotient ha hb relation _ ih =>
    obtain ⟨k, hk, he⟩ := ih degree
    have congr : (C a * before) % q = (C b * after) % q :=
      mod_eq_of_dvd_sub ⟨quotient, relation⟩
    rw [constant_mul_mod, constant_mul_mod] at congr
    have after_rest : after % q = C (b⁻¹ * a) * (before % q) := by
      rw [map_mul, mul_assoc, congr, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb.ne',
        map_one, one_mul]
    refine ⟨k * (b⁻¹ * a), mul_pos hk (mul_pos (inv_pos.mpr hb) ha), ?_⟩
    calc
      -out = C k * -(after % q) := he
      _ = C k * (C (b⁻¹ * a) * -(before % q)) := by simp only [after_rest, mul_neg]
      _ = _ := by rw [← mul_assoc, ← map_mul]

/-- The nonzero positive factor is a unit over the rationals.
Each step preserves the common divisors of the pair. -/
theorem common_divisors {d p q r : Polynomial ℚ} {k : ℚ} (hk : 0 < k)
    (step : r = C k * -(p % q)) :
    (d ∣ p ∧ d ∣ q) ↔ (d ∣ q ∧ d ∣ r) := by
  have step' : p % q = C (-k⁻¹) * r := by
    rw [step, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hk.ne',
      map_neg, map_one, neg_mul_neg, one_mul]
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨hq, ?_⟩
    have hmod : d ∣ p % q := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact dvd_sub hp (dvd_mul_of_dvd_left hq _)
    rw [step, mul_comm]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hmod) _
  · rintro ⟨hq, hr⟩
    refine ⟨?_, hq⟩
    have hmod : d ∣ p % q := by
      rw [step', mul_comm]
      exact dvd_mul_of_dvd_left hr _
    calc
      d ∣ q * (p / q) + p % q := dvd_add (dvd_mul_of_dvd_left hq _) hmod
      _ = p := EuclideanDomain.div_add_mod p q

/-- One trace covers both primitive derivative normalisation and each
primitive negative remainder. Its final nonzero entry is the gcd up to a unit. -/
inductive SignedTrace : Polynomial ℚ → Polynomial ℚ → List (Polynomial ℚ) →
    Polynomial ℚ → Prop
  | done {p : Polynomial ℚ} (nonzero : p ≠ 0) : SignedTrace p 0 [p] p
  | step {p q r last : Polynomial ℚ} {ps : List (Polynomial ℚ)} {k : ℚ}
      (scale : 0 < k) (divisor : q ≠ 0) (identity : r = C k * -(p % q))
      (rest : SignedTrace q r ps last) : SignedTrace p q (p :: ps) last

theorem trace_common_divisors {p q last : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    (trace : SignedTrace p q ps last) (d : Polynomial ℚ) :
    (d ∣ p ∧ d ∣ q) ↔ d ∣ last := by
  induction trace with
  | done => simp
  | step scale _ identity _ ih => exact (common_divisors scale identity).trans ih

theorem terminal_divides_derivative {p d last : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    {a : ℚ} (positive : 0 < a) (normalise : d = C a * p.derivative)
    (trace : SignedTrace p d ps last) :
    last ∣ p ∧ last ∣ p.derivative := by
  obtain ⟨hp, hd⟩ := (trace_common_divisors trace last).mpr dvd_rfl
  refine ⟨hp, ?_⟩
  have h : p.derivative = C a⁻¹ * d := by
    rw [normalise, ← mul_assoc, ← map_mul, inv_mul_cancel₀ positive.ne', map_one, one_mul]
  rw [h, mul_comm]
  exact dvd_mul_of_dvd_left hd _

open ExactCIs.Unconditional.SturmVariation
open ExactCIs.Unconditional.SturmSequence (realValue realValue_continuous)

theorem trace_head {p q last : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    (trace : SignedTrace p q ps last) : ∃ tail, ps = p :: tail := by
  cases trace <;> exact ⟨_, rfl⟩

theorem trace_shape {p q last : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    (trace : SignedTrace p q ps last) :
    (q = 0 ∧ ps = [p]) ∨ ∃ tail, ps = p :: q :: tail := by
  cases trace with
  | done _ => exact Or.inl ⟨rfl, rfl⟩
  | step _ _ _ rest =>
    obtain ⟨tail, he⟩ := trace_head rest
    exact Or.inr ⟨tail, by rw [he]⟩

/-- The scaled primitive remainder sequence already satisfies the local
Sturm chain contract. No construction of a second full rational PRS is needed. -/
theorem trace_chain {p q last : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    (trace : SignedTrace p q ps last) (terminal : last.natDegree = 0) :
    Chain (ps.map realValue) := by
  induction trace with
  | @done p nonzero =>
    change Continuous (realValue p) ∧ ∀ x, realValue p x ≠ 0
    refine ⟨realValue_continuous _, ?_⟩
    intro x
    have hp : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero terminal
    have hc : p.coeff 0 ≠ 0 := by
      intro h
      exact nonzero (by rw [hp, h, map_zero])
    have val : realValue p x = (p.coeff 0 : ℝ) := by
      calc
        _ = realValue (C (p.coeff 0)) x := congrArg (fun f => realValue f x) hp
        _ = _ := by simp [realValue]
    rw [val]
    exact Rat.cast_ne_zero.mpr hc
  | @step p q r last ps k scale divisor identity rest ih =>
    specialize ih terminal
    rcases trace_shape rest with ⟨_, shape⟩ | ⟨tail, shape⟩
    · rw [shape] at ih ⊢
      exact ⟨realValue_continuous _, ih, trivial⟩
    · rw [shape] at ih ⊢
      refine ⟨realValue_continuous _, ih, ?_⟩
      intro x hq
      have hn := ih.no_common_root hq
      have he : realValue p x = realValue (p % q) x := by
        have h := congrArg (fun f => realValue f x) (EuclideanDomain.div_add_mod p q)
        simpa [realValue, hq, show (q.map (Rat.castHom ℝ)).eval x = 0 from hq] using h.symm
      have hr : realValue r x = -(k : ℝ) * realValue p x := by
        rw [identity, he]
        simp [realValue]
      rw [hr] at hn ⊢
      have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast scale
      have hp : realValue p x ≠ 0 := by
        intro h
        simp [h] at hn
      have neg : 0 < (k : ℝ) * (realValue p x) ^ 2 := mul_pos hk (sq_pos_of_ne_zero hp)
      nlinarith [neg]

/-- Replacing the primitive first derivative by the mathematical
derivative preserves the chain and the exact comparison of endpoint signs. -/
theorem unscale_derivative {f g : ℝ → ℝ} {tail : List (ℝ → ℝ)} {a : ℝ}
    (positive : 0 < a) (continuous : Continuous g)
    (valid : Chain (f :: (fun x => a * g x) :: tail)) :
    Chain (f :: g :: tail) := by
  cases tail with
  | nil =>
    refine ⟨valid.1, ⟨continuous, ?_⟩, trivial⟩
    intro x zero
    exact valid.2.1.2 x (by simp [zero])
  | cons p rest =>
    refine ⟨valid.1, ⟨continuous, valid.2.1.2.1, ?_⟩, ?_⟩
    · cases rest with
      | nil => trivial
      | cons q rest =>
        intro x zero
        have h : (a * g x) * q x < 0 := valid.2.1.2.2 x zero
        rw [mul_assoc] at h
        exact neg_of_mul_neg_right h positive.le
    · intro x zero
      exact valid.2.2 x (by simp [zero])

theorem unscale_variations (f g : ℝ → ℝ) (tail : List (ℝ → ℝ)) {a : ℝ}
    (positive : 0 < a) (x : ℝ) :
    variationAt (f :: (fun y => a * g y) :: tail) x =
      variationAt (f :: g :: tail) x := by
  have h : SignType.sign (a * g x) = SignType.sign (g x) := by
    rcases lt_trichotomy (g x) 0 with h | h | h
    · rw [sign_neg h, sign_neg (mul_neg_of_pos_of_neg positive h)]
    · simp [h]
    · rw [sign_pos h, sign_pos (mul_pos positive h)]
  simp [variationAt, h]

/-- Applied after squarefree preprocessing when necessary, the exact
variation comparison detects every root between the rejected endpoints. -/
theorem trace_detects_root {p d last : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    {a : ℚ} (positive : 0 < a) (normalised : d = C a * p.derivative)
    (nonzero : p ≠ 0) (derivative_nonzero : d ≠ 0)
    (trace : SignedTrace p d ps last) (terminal : last.natDegree = 0)
    (right : realValue p 1 ≠ 0) :
    variationAt (ps.map realValue) 1 < variationAt (ps.map realValue) 0 ↔
      ∃ x ∈ Ioo (0 : ℝ) 1, realValue p x = 0 := by
  rcases trace_shape trace with ⟨zero, _⟩ | ⟨tail, shape⟩
  · exact (derivative_nonzero zero).elim
  let realP := p.map (Rat.castHom ℝ)
  have nonzeroReal : realP ≠ 0 := by
    simpa [realP] using nonzero
  have hd : realValue d = fun x => (a : ℝ) * realP.derivative.eval x := by
    funext x
    simp [normalised, realValue, realP, Polynomial.derivative_map]
  have hpos : (0 : ℝ) < a := by exact_mod_cast positive
  have chain := trace_chain trace terminal
  rw [shape, List.map_cons, List.map_cons, hd] at chain ⊢
  have proper := unscale_derivative hpos realP.derivative.continuous chain
  rw [unscale_variations _ _ _ hpos, unscale_variations _ _ _ hpos]
  have count := ExactCIs.Unconditional.SturmRootCount.count_roots_Ioc
    realP (tail.map realValue) nonzeroReal proper (zero_le_one : (0 : ℝ) ≤ 1)
  change variationAt (realP.eval :: realP.derivative.eval :: tail.map realValue) 1 <
    variationAt (realP.eval :: realP.derivative.eval :: tail.map realValue) 0 ↔ _
  rw [← Nat.sub_pos_iff_lt, count, Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨root, after, before⟩ := Finset.mem_filter.mp hx
    have eq := (Polynomial.mem_roots nonzeroReal).mp (Multiset.mem_toFinset.mp root)
    exact ⟨x, ⟨after, lt_of_le_of_ne before (fun h => right (h ▸ eq))⟩, eq⟩
  · rintro ⟨x, hx, root⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzeroReal).mpr root), hx.1, hx.2.le⟩⟩

/-- Removing a divisor of both H and H' preserves every root of H.
The derivative-divisibility criterion accounts for arbitrarily repeated roots. -/
theorem quotient_preserves_roots {K : Type*} [Field K] [CharZero K]
    {p g squareFree : Polynomial K} (hp : p ≠ 0) (factor : p = g * squareFree)
    (gDerivative : g ∣ p.derivative) (x : K) :
    p.IsRoot x ↔ squareFree.IsRoot x := by
  constructor
  · apply isRoot_of_isRoot_of_dvd_derivative_mul hp
    obtain ⟨f, hf⟩ := gDerivative
    exact ⟨f, by rw [hf, factor]; ring⟩
  · intro h
    rw [factor, IsRoot, eval_mul, h.eq_zero, mul_zero]

/-- The returned integer quotient is evaluated at real nuisance points.
Exact multiplication and derivative divisibility commute with that embedding. -/
theorem quotient_preserves_real_roots {p g squareFree : Polynomial ℚ}
    (hp : p ≠ 0) (factor : p = g * squareFree)
    (gDerivative : g ∣ p.derivative) (x : ℝ) :
    realValue p x = 0 ↔ realValue squareFree x = 0 := by
  let embed := Rat.castHom ℝ
  have pNonzero : p.map embed ≠ 0 := by simpa [embed] using hp
  have mapped := congrArg (Polynomial.map embed) factor
  rw [Polynomial.map_mul] at mapped
  have derivative : g.map embed ∣ (p.map embed).derivative := by
    obtain ⟨f, hf⟩ := gDerivative
    refine ⟨f.map embed, ?_⟩
    rw [derivative_map, hf, Polynomial.map_mul]
  exact quotient_preserves_roots pNonzero mapped derivative x

theorem closed_threshold {p : Polynomial ℝ} (left : p.eval 0 < 0) (right : p.eval 1 < 0) :
    (∃ q ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval q) ↔
      ∃ q ∈ Ioo (0 : ℝ) 1, p.eval q = 0 := by
  constructor
  · rintro ⟨q, hq, good⟩
    have qlt : q < 1 := lt_of_le_of_ne hq.2 (fun he => (not_le_of_gt right) (he ▸ good))
    obtain ⟨x, hx, zero⟩ := intermediate_value_Icc hq.1 p.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (p.eval 0) (p.eval q) from ⟨left.le, good⟩)
    have xpos : 0 < x := lt_of_le_of_ne hx.1 (fun he =>
      left.ne (show p.eval 0 = 0 from he ▸ zero))
    exact ⟨x, ⟨xpos, hx.2.trans_lt qlt⟩, zero⟩
  · rintro ⟨q, hq, zero⟩
    exact ⟨q, ⟨hq.1.le, hq.2.le⟩, zero.ge⟩

/-- The threshold decision on the squarefree representative is equivalent
to acceptance using the original signed polynomial, including tangencies. -/
theorem signed_threshold_sound {p d last original : Polynomial ℚ} {ps : List (Polynomial ℚ)}
    {a : ℚ} (positive : 0 < a) (normalised : d = C a * p.derivative)
    (nonzero : p ≠ 0) (derivative_nonzero : d ≠ 0)
    (trace : SignedTrace p d ps last) (terminal : last.natDegree = 0)
    (roots : ∀ x, realValue original x = 0 ↔ realValue p x = 0)
    (left : realValue original 0 < 0) (right : realValue original 1 < 0) :
    (variationAt (ps.map realValue) 1 < variationAt (ps.map realValue) 0) ↔
      ∃ q ∈ Icc (0 : ℝ) 1, 0 ≤ realValue original q := by
  have hright : realValue p 1 ≠ 0 := fun h => right.ne ((roots 1).mpr h)
  rw [trace_detects_root positive normalised nonzero derivative_nonzero trace terminal hright]
  have threshold := closed_threshold (p := original.map (Rat.castHom ℝ)) left right
  change (∃ q ∈ Icc (0 : ℝ) 1, 0 ≤ realValue original q) ↔
    (∃ q ∈ Ioo (0 : ℝ) 1, realValue original q = 0) at threshold
  rw [threshold]
  exact exists_congr fun x => and_congr_right fun _ => (roots x).symm

end ExactCIs.Production.FixedNull
