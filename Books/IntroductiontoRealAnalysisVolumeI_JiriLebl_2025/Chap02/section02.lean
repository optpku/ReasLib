module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section01

public import ReasLib.Analysis.SpecificLimits.Real
public import ReasLib.Analysis.SpecificLimits.NewtonSqrt
public import ReasLib.Analysis.SpecificLimits.QuadraticRecursion
public import ReasLib.Analysis.Real.Sequence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section Chap02
section Section02

/-- Lemma 2.2.1 (Squeeze lemma): If real sequences `a`, `x`, `b` satisfy
`a n ≤ x n ≤ b n` for every `n`, and both `a` and `b` converge to the same
limit `l`, then `x` also converges to `l`, so
`lim_{n → ∞} x_n = lim_{n → ∞} a_n = lim_{n → ∞} b_n`. -/
lemma squeeze_converges {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergesTo x l := by
  exact (convergesTo_iff_tendsto _ _).2
    (((convergesTo_iff_tendsto _ _).1 ha).squeeze
      ((convergesTo_iff_tendsto _ _).1 hb) hax hxb)

/-- A sequence squeezed between two convergent sequences with common limit is
itself convergent with that limit. -/
lemma squeeze_convergentSequence {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergentSequence x :=
  ⟨l, squeeze_converges (a := a) (b := b) (x := x) (l := l) hax hxb ha hb⟩

/- Example 2.2.2: By bounding `1 / (n √n)` (starting at `n = 1`) between the
constant `0` sequence and `1 / n`, and using the squeeze lemma together with
`lim_{n → ∞} 1 / n = 0`, we conclude `lim_{n → ∞} 1 / (n √n) = 0`. -/
#check (Real.inv_mul_sqrt_bounds : ∀ n : ℕ,
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ∧
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1))

/- Example 2.2.2 -/
#check (Real.tendsto_inv_mul_sqrt :
  Filter.Tendsto
    (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)))
    Filter.atTop (nhds (0 : ℝ)))

/-- Lemma 2.2.3: If convergent real sequences `x` and `y` satisfy
`x n ≤ y n` for every `n`, then their limits obey
`lim_{n → ∞} x_n ≤ lim_{n → ∞} y_n`. -/
lemma limit_le_of_pointwise_le {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m)
    (hxy : ∀ n : ℕ, x n ≤ y n) :
    l ≤ m := by
  exact le_of_tendsto_of_tendsto' ((convergesTo_iff_tendsto _ _).1 hx)
    ((convergesTo_iff_tendsto _ _).1 hy) hxy

/- Corollary 2.2.4 -/
#check (ge_of_tendsto' :
  ∀ {x : ℕ → ℝ} {l : ℝ},
    Filter.Tendsto x Filter.atTop (nhds l) →
    (∀ n : ℕ, 0 ≤ x n) → 0 ≤ l)

/- Corollary 2.2.4 -/
#check (ge_of_tendsto' :
  ∀ {x : ℕ → ℝ} {a l : ℝ},
    Filter.Tendsto x Filter.atTop (nhds l) →
    (∀ n : ℕ, a ≤ x n) → a ≤ l)

/- Corollary 2.2.4 -/
#check (le_of_tendsto' :
  ∀ {x : ℕ → ℝ} {b l : ℝ},
    Filter.Tendsto x Filter.atTop (nhds l) →
    (∀ n : ℕ, x n ≤ b) → l ≤ b)

/-- Corollary 2.2.4: (i) If a convergent real sequence has nonnegative terms,
then its limit is nonnegative. (ii) If a convergent real sequence is bounded
between real numbers `a` and `b`, then its limit also lies between `a` and
`b`. -/
lemma limit_nonneg_and_between_bounds :
    (∀ {x : RealSequence} {l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, 0 ≤ x n) → 0 ≤ l) ∧
      (∀ {x : RealSequence} {a b l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, a ≤ x n) → (∀ n : ℕ, x n ≤ b) →
          a ≤ l ∧ l ≤ b) := by
  constructor
  · intro x l hx h_nonneg
    exact ge_of_tendsto' ((convergesTo_iff_tendsto _ _).1 hx) h_nonneg
  · intro x a b l hx hax hxb
    exact ⟨ge_of_tendsto' ((convergesTo_iff_tendsto _ _).1 hx)
        hax,
      le_of_tendsto' ((convergesTo_iff_tendsto _ _).1 hx)
        hxb⟩

/-- Proposition 2.2.5: For convergent real sequences `x` and `y`, the usual
algebraic operations preserve convergence. (i) The sum sequence converges to
the sum of the limits. (ii) The difference sequence converges to the
difference of the limits. (iii) The termwise product converges to the product
of the limits. (iv) If `lim_{n → ∞} y_n ≠ 0` and every `y n ≠ 0`, then the
quotient sequence converges to the quotient of the limits. -/
lemma limit_add_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n + y n) (l + m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have h := hx'.add hy'
  exact (convergesTo_iff_tendsto (fun n : ℕ => x n + y n) (l + m)).2 h

/-- The limit of the difference of two convergent real sequences is the
difference of their limits. -/
lemma limit_sub_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n - y n) (l - m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have h := hx'.sub hy'
  simpa [sub_eq_add_neg] using
    (convergesTo_iff_tendsto (fun n : ℕ => x n - y n) (l - m)).2 h

/-- The limit of the termwise product of two convergent real sequences is the
product of their limits. -/
lemma limit_mul_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n * y n) (l * m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have h := hx'.mul hy'
  exact (convergesTo_iff_tendsto (fun n : ℕ => x n * y n) (l * m)).2 h

/-- If a convergent real sequence `y` has nonzero limit and no zero terms,
then the termwise quotient of convergent sequences `x` and `y` converges to
the quotient of their limits. -/
lemma limit_div_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) (hm : m ≠ 0)
    (hy_ne_zero : ∀ n : ℕ, y n ≠ 0) :
    ConvergesTo (fun n : ℕ => x n / y n) (l / m) := by
  have _hy_ne_zero_eventually : ∀ᶠ n in Filter.atTop, y n ≠ 0 :=
    Filter.Eventually.of_forall hy_ne_zero
  exact (convergesTo_iff_tendsto _ _).2
    (((convergesTo_iff_tendsto _ _).1 hx).div ((convergesTo_iff_tendsto _ _).1 hy) hm)

/-- Proposition 2.2.6: If a convergent real sequence satisfies `x n ≥ 0` for
every `n`, then its termwise square roots converge to the square root of its
limit, i.e. `lim_{n → ∞} √(x_n) = √(lim_{n → ∞} x_n)`. -/
lemma limit_sqrt_of_nonneg {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) :
    ConvergesTo (fun n : ℕ => Real.sqrt (x n)) (Real.sqrt l) := by
  have _hx_nonneg : ∀ n : ℕ, 0 ≤ x n := h_nonneg
  exact (convergesTo_iff_tendsto _ _).2 ((convergesTo_iff_tendsto _ _).1 hx).sqrt

/- Proposition 2.2.7: If a real sequence `x` converges, then its termwise
absolute values also converge, and the limit is the absolute value of the
original limit, so `lim_{n → ∞} |x_n| = |lim_{n → ∞} x_n|`. -/
#check (Filter.Tendsto.abs :
  ∀ {x : RealSequence} {l : ℝ},
    Filter.Tendsto x Filter.atTop (nhds l) →
    Filter.Tendsto (fun n : ℕ => |x n|) Filter.atTop (nhds |l|))

/-- The absolute value of a convergent real sequence is also convergent. -/
lemma abs_convergentSequence {x : RealSequence}
    (hx : ConvergentSequence x) :
    ConvergentSequence (fun n : ℕ => |x n|) := by
  rcases hx with ⟨l, hl⟩
  exact ⟨|l|,
    (convergesTo_iff_tendsto _ _).2
      ((convergesTo_iff_tendsto _ _).1 hl).abs⟩

/- Example 2.2.8: Starting from `x₁ = 2` and defining
`x_{n+1} = x_n - (x_n^2 - 2) / (2 x_n)`, the recursion is well-defined because
each term stays positive. The sequence is monotone decreasing and bounded
below, so it converges; taking limits in the recurrence gives `x = √2`, so
the limit equals `√2`. -/
#check (_root_.sqrtTwoNewtonSequence : RealSequence)

#check (_root_.sqrtTwoNewtonSequence_zero : sqrtTwoNewtonSequence 0 = 2)
#check (_root_.sqrtTwoNewtonSequence_succ : ∀ n : ℕ,
  sqrtTwoNewtonSequence (n + 1) = sqrtTwoNewtonSequence n -
    ((sqrtTwoNewtonSequence n) ^ 2 - 2) / (2 * sqrtTwoNewtonSequence n))

/- Every term of the Newton sequence for `√2` is positive, so the recurrence
is well-defined. -/
#check (_root_.sqrtTwoNewtonSequence_pos : ∀ n : ℕ, 0 < sqrtTwoNewtonSequence n)

/- For every `n`, `(x_n)^2 - 2` is nonnegative along the Newton sequence. -/
#check (_root_.sqrtTwoNewtonSequence_sq_sub_two_nonneg : ∀ n : ℕ, 0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2)

/- Example 2.2.8 -/
#check (Real.antitone_sqrtTwoNewtonSequence : Antitone sqrtTwoNewtonSequence)

/- Example 2.2.8 -/
#check (Real.tendsto_sqrtTwoNewtonSequence :
  Filter.Tendsto sqrtTwoNewtonSequence Filter.atTop (nhds (Real.sqrt 2)))

/-- The Newton sequence for `√2` stays positive, decreases monotonically, and
converges to `√2`. -/
lemma sqrtTwoNewtonSequence_converges :
    (∀ n : ℕ, 0 < sqrtTwoNewtonSequence n) ∧
      MonotoneDecreasingSequence sqrtTwoNewtonSequence ∧
        ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  exact ⟨sqrtTwoNewtonSequence_pos,
    (monotoneDecreasingSequence_iff_antitone _).2
      Real.antitone_sqrtTwoNewtonSequence,
    (convergesTo_iff_tendsto _ _).2 Real.tendsto_sqrtTwoNewtonSequence⟩

/- Example 2.2.9: For the recursion `x_{n+1} = x_n^2 + x_n`, starting at
`x₁ = 1` yields an unbounded sequence and hence no limit, while starting at
`x₁ = 0` gives the constant zero sequence whose limit is `0`. The long-term
behavior therefore depends on the initial value. -/
#check (_root_.quadraticRecursiveSequence : ℝ → RealSequence)

#check (_root_.quadraticRecursiveSequence_zero : ∀ x₁ : ℝ,
  quadraticRecursiveSequence x₁ 0 = x₁)
#check (_root_.quadraticRecursiveSequence_succ : ∀ (x₁ : ℝ) (n : ℕ),
  quadraticRecursiveSequence x₁ (n + 1) =
    (quadraticRecursiveSequence x₁ n) ^ 2 + quadraticRecursiveSequence x₁ n)

/- Lower bound for the quadratic recursion started at `1`. -/
#check (_root_.quadraticRecursiveSequence_one_lower_bound : ∀ n : ℕ, quadraticRecursiveSequence 1 n ≥ (n : ℝ) + 1)

/- Example 2.2.9 -/
#check (Real.not_isBounded_range_quadraticRecursiveSequence_one :
  ¬ Bornology.IsBounded (Set.range (quadraticRecursiveSequence 1)))

/- Example 2.2.9 -/
#check (Real.not_exists_tendsto_quadraticRecursiveSequence_one :
  ¬ ∃ l : ℝ,
    Filter.Tendsto (quadraticRecursiveSequence 1) Filter.atTop (nhds l))

/- The quadratic recursion started at `0` is identically zero. -/
#check (_root_.quadraticRecursiveSequence_zero_eq_zero : ∀ n : ℕ, quadraticRecursiveSequence 0 n = 0)

/- Example 2.2.9 -/
#check (Real.tendsto_quadraticRecursiveSequence_zero :
  Filter.Tendsto (quadraticRecursiveSequence 0) Filter.atTop (nhds (0 : ℝ)))

/-- Proposition 2.2.10: If `x` is a real sequence and there exists `x₀ : ℝ`
and a convergent sequence `a` with `lim_{n → ∞} a_n = 0` such that
`|x_n - x₀| ≤ a_n` for every `n`, then `x` converges to `x₀`. -/
lemma converges_of_abs_sub_le_converging_to_zero {x a : RealSequence} {x₀ : ℝ}
    (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergesTo x x₀ := by
  apply (convergesTo_iff_tendsto _ _).2
  apply tendsto_iff_dist_tendsto_zero.2
  simpa only [Real.dist_eq] using
    (squeeze_zero (fun n => abs_nonneg (x n - x₀)) hbound
      ((convergesTo_iff_tendsto _ _).1 ha))

/-- A sequence controlled by a convergent error term with vanishing limit is
convergent. -/
lemma convergentSequence_of_abs_sub_le_converging_to_zero {x a : RealSequence}
    {x₀ : ℝ} (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergentSequence x :=
  ⟨x₀, converges_of_abs_sub_le_converging_to_zero (x := x) (a := a) (x₀ := x₀)
      ha hbound⟩

/-- Proposition 2.2.11: Let `c > 0`. (i) If `c < 1`, then `lim_{n → ∞} c^n = 0`.
(ii) If `c > 1`, then the sequence `(c^n)` is unbounded. -/
lemma pow_sequence_converges_or_unbounded {c : ℝ} (hc_pos : 0 < c) :
    (c < 1 → ConvergesTo (fun n : ℕ => c ^ n) 0) ∧
      (1 < c → ¬ BoundedSequence (fun n : ℕ => c ^ n)) := by
  constructor
  · intro hc_lt
    have h_abs : |c| < 1 := by
      simpa [abs_of_pos hc_pos] using hc_lt
    have h_lim :
        Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one h_abs
    exact (convergesTo_iff_tendsto (fun n : ℕ => c ^ n) 0).2 h_lim
  · intro hc_gt hbounded
    rcases hbounded with ⟨B, hB⟩
    have h_tendsto :
        Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hc_gt
    have h_eventually := (Filter.tendsto_atTop.1 h_tendsto) (B + 1)
    rcases (Filter.eventually_atTop.1 h_eventually) with ⟨N, hN⟩
    have h_ge : B + 1 ≤ c ^ N := hN N (le_rfl)
    have h_abs_eq :
        |c ^ N| = c ^ N := by
      have h_nonneg : 0 ≤ c ^ N := pow_nonneg (le_of_lt hc_pos) _
      exact abs_of_nonneg h_nonneg
    have h_bound := hB N
    have h_contra : False := by
      have h_le : c ^ N ≤ B := by
        simpa [h_abs_eq] using h_bound
      linarith
    exact h_contra.elim

/- Lemma 2.2.12 (Ratio test for sequences): For a real sequence `x` with
no zero terms, suppose the limit `L = lim_{n → ∞} |x_{n+1}| / |x_n|` exists.
(i) If `L < 1`, then `x` converges to `0`. (ii) If `L > 1`, then `x` is
unbounded and therefore diverges. -/
#check (Real.ratio_test_for_sequences :
  ∀ (x : RealSequence) (L : ℝ),
    (∀ n : ℕ, x n ≠ 0) →
    Filter.Tendsto (fun n : ℕ => |x (n + 1)| / |x n|)
      Filter.atTop (nhds L) →
    (L < 1 → Filter.Tendsto x Filter.atTop (nhds (0 : ℝ))) ∧
      (1 < L → ¬ Bornology.IsBounded (Set.range x)))

/- Example 2.2.13: Applying the ratio test with
`|x_{n+1}| / |x_n| = 2 / (n + 1)`, we obtain
`lim_{n → ∞} (2^n / n!) = 0`. -/
/- Example 2.2.13 -/
#check (Real.pow_two_over_factorial_nonzero :
  ∀ n : ℕ, (2 : ℝ) ^ n / (Nat.factorial n) ≠ 0)

/- Example 2.2.13 -/
#check (Real.tendsto_pow_two_over_factorial_ratio :
  Filter.Tendsto
    (fun n : ℕ =>
      |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
        |(2 : ℝ) ^ n / (Nat.factorial n)|)
    Filter.atTop (nhds (0 : ℝ)))

/- Example 2.2.13 -/
#check (FloorSemiring.tendsto_pow_div_factorial_atTop (2 : ℝ) :
  Filter.Tendsto
    (fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n))
    Filter.atTop (nhds (0 : ℝ)))

/-- Example 2.2.14: Using the ratio test on the sequence `(n / (1 + ε)^n)`,
for any `ε > 0` we get `n / (1 + ε)^n → 0`, which forces
`1 ≤ n^(1/n) < 1 + ε` for large `n`. Hence `lim_{n → ∞} n^(1/n) = 1`. -/
lemma nth_root_sequence_converges_to_one :
    ConvergesTo (fun n : ℕ => ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ))) 1 := by
  apply (convergesTo_iff_tendsto _ _).2
  have hshift : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ)) Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  exact _root_.tendsto_rpow_div.comp hshift

end Section02
end Chap02
