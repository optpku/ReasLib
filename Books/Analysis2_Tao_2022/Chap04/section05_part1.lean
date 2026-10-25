module


public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import ReasLib.Analysis.SpecialFunctions.Exponential
public import ReasLib.Analysis.SpecialFunctions.LogSeries
public import ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic

@[expose] public section

section Chap04
section Section05

open scoped Topology

/-- Definition 4.5.1 (Exponential function): for every real number x,
the exponential function is given by the power series
exp(x) := ∑' n : ℕ, x^n / n!. -/
noncomputable def realExpSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

/- Definition 4.5.2 (Euler's number): Euler's number `e` is defined by
`realEulerNumber = Real.exp 1`, with series expansion `e = ∑' n : ℕ, 1 / n!`. -/
#check (realEulerNumber : ℝ)

/-- Definition 4.5.3 (Natural logarithm): the natural logarithm is the function
`log : (0, ∞) → ℝ`, also denoted `ln`, defined as the inverse of `exp : ℝ → (0, ∞)`. -/
noncomputable def naturalLog : Set.Ioi (0 : ℝ) → ℝ :=
  fun x => Real.log x

/-- The restricted natural logarithm and exponential satisfy
`exp (naturalLog x) = x` for `x > 0` and `naturalLog (exp y) = y`. -/
theorem naturalLog_inverse_exp :
    (∀ x : Set.Ioi (0 : ℝ), Real.exp (naturalLog x) = x.1) ∧
    (∀ y : ℝ, naturalLog ⟨Real.exp y, Real.exp_pos y⟩ = y) := by
  constructor
  · intro x
    simpa [naturalLog] using (Real.exp_log x.2)
  · intro y
    simpa [naturalLog] using (Real.log_exp y)

/-- The defining series `∑ n, 1 / n!` for Euler's number is summable in `ℝ`. -/
lemma summable_one_div_factorial :
    Summable (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) := by
  simpa using (Real.summable_pow_div_factorial (1 : ℝ))

/- Euler's number has the reciprocal-factorial series expansion. -/
#check (realEulerNumber_eq_tsum :
  realEulerNumber = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ))

/-- Proposition 4.5.1: for every real number `x`, the exponential function satisfies
`Real.exp x = realEulerNumber ^ x` (that is, `exp(x) = e^x`). -/
theorem real_exp_eq_eulerNumber_rpow :
    ∀ x : ℝ, Real.exp x = realEulerNumber ^ x := by
  intro x
  simpa [realEulerNumber] using (Real.exp_one_rpow x).symm

/-- Theorem 4.5.1 (Basic properties of exp, part (a)): for every real number `x`,
the series `∑' n : ℕ, x^n / n!` is absolutely convergent. In particular,
`Real.exp x = ∑' n : ℕ, x^n / n!` for all `x`, the associated power series has
infinite radius of convergence, and `Real.exp` is real analytic on `ℝ`. -/
theorem exp_basic_properties_part_a :
    (∀ x : ℝ, Summable (fun n : ℕ => |x ^ n / (n.factorial : ℝ)|)) ∧
    (∀ x : ℝ, Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ)) ∧
    (NormedSpace.expSeries ℝ ℝ).radius = ⊤ ∧
    AnalyticOn ℝ Real.exp Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine Summable.congr (NormedSpace.norm_expSeries_div_summable (𝔸 := ℝ) (x := x)) ?_
    intro n
    rw [Real.norm_eq_abs]
  · intro x
    rw [Real.exp_eq_exp_ℝ]
    simpa using
      congrArg (fun f : ℝ → ℝ => f x) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))
  · simpa using (NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ) (𝔸 := ℝ))
  · simpa using (analyticOn_rexp : AnalyticOn ℝ Real.exp Set.univ)

/-- Theorem 4.5.2 (Basic properties of `exp`, part (b)): the function `exp : ℝ → ℝ`
is differentiable on `ℝ`, and for every `x : ℝ`, we have `exp'(x) = exp(x)`. -/
theorem exp_basic_properties_part_b :
    Differentiable ℝ Real.exp ∧ ∀ x : ℝ, deriv Real.exp x = Real.exp x := by
  constructor
  · simpa using (Real.differentiable_exp : Differentiable ℝ Real.exp)
  · intro x
    simpa using congrArg (fun f : ℝ → ℝ => f x) (Real.deriv_exp : deriv Real.exp = Real.exp)

/-- Theorem 4.5.3 (Basic properties of `exp`, part (c)): the function `exp` is
continuous on `ℝ`. Moreover, for every `a, b : ℝ`,
`∫ x in a..b, exp x = exp b - exp a`. -/
theorem exp_basic_properties_part_c :
    Continuous Real.exp ∧
    ∀ a b : ℝ, (∫ x in a..b, Real.exp x) = Real.exp b - Real.exp a := by
  constructor
  · simpa using (Real.continuous_exp : Continuous Real.exp)
  · intro a b
    simpa using (intervalIntegral.integral_exp a b)

/- Theorem 4.5.4 (Basic properties of `exp`, part (d)): for all `x, y : ℝ`,
`exp (x + y) = exp x * exp y`. -/
#check (Real.exp_add : ∀ x y : ℝ, Real.exp (x + y) = Real.exp x * Real.exp y)

/-- Theorem 4.5.5 (Basic properties of `exp`, part (e)): `exp 0 = 1`. Moreover,
for every `x : ℝ`, we have `exp x > 0` and `exp (-x) = 1 / exp x`. -/
theorem exp_basic_properties_part_e :
    Real.exp 0 = 1 ∧ ∀ x : ℝ, Real.exp x > 0 ∧ Real.exp (-x) = 1 / Real.exp x := by
  constructor
  · simpa using (Real.exp_zero : Real.exp 0 = 1)
  · intro x
    constructor
    · exact Real.exp_pos x
    · simpa [one_div] using (Real.exp_neg x)

/-- Theorem 4.5.6 (Basic properties of `exp`, part (f)): the function `exp` is
strictly increasing on `ℝ`. Equivalently, for all `x, y : ℝ`,
`y > x ↔ Real.exp y > Real.exp x`. -/
theorem exp_basic_properties_part_f :
    StrictMono Real.exp ∧ ∀ x y : ℝ, y > x ↔ Real.exp y > Real.exp x := by
  constructor
  · intro x y hxy
    exact (Real.exp_lt_exp).2 hxy
  · intro x y
    simpa [gt_iff_lt] using (Real.exp_lt_exp : Real.exp x < Real.exp y ↔ x < y).symm

/-- Theorem 4.5.7 (Logarithm properties, part (a)): for every `x > 0`,
the derivative of `ln` is `ln'(x) = 1 / x`. In particular, for any `0 < a < b`,
`∫ x in a..b, (1 / x) = ln(b) - ln(a)`. -/
theorem logarithm_properties_part_a :
    (∀ x : ℝ, 0 < x → deriv Real.log x = 1 / x) ∧
    (∀ a b : ℝ, 0 < a → a < b → (∫ x in a..b, (1 / x)) = Real.log b - Real.log a) := by
  constructor
  · intro x _hx
    simpa [one_div] using (Real.deriv_log x)
  · intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    calc
      (∫ x in a..b, (1 / x)) = Real.log (b / a) := integral_one_div_of_pos ha hb
      _ = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'

/-- Theorem 4.5.8 (Logarithm properties, part (b)): for all `x, y > 0`,
`ln (xy) = ln x + ln y`. -/
theorem logarithm_properties_part_b :
    ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y := by
  intro x y hx hy
  exact Real.log_mul (ne_of_gt hx) (ne_of_gt hy)

/-- Theorem 4.5.9 (Logarithm properties, part (c)): `ln(1) = 0`. Moreover,
for every `x > 0`, `ln(1 / x) = -ln(x)`. -/
theorem logarithm_properties_part_c :
    Real.log 1 = 0 ∧ ∀ x : ℝ, 0 < x → Real.log (1 / x) = -Real.log x := by
  constructor
  · exact Real.log_one
  · intro x _hx
    simpa [one_div] using (Real.log_inv x)

/-- Theorem 4.5.10 (Logarithm properties, part (d)): for any `x > 0` and
`y : ℝ`, one has `ln (x^y) = y ln x`, where `x^y` is defined by
`x^y = exp (y ln x)`. -/
theorem logarithm_properties_part_d :
    ∀ x y : ℝ, 0 < x → Real.log (x ^ y) = y * Real.log x := by
  intro x y hx
  exact Real.log_rpow hx y

/-- Theorem 4.5.11 (Logarithm properties, part (e)): the logarithm has its power
series on `(-1, 1)` after substitution, is analytic at one, and its centered
series converges at distance less than one and diverges at distance greater than one. -/
theorem logarithm_properties_part_e :
    (∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 →
      Real.log (1 - x) =
        -∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ∧
    AnalyticAt ℝ Real.log 1 ∧
    (∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 2 →
      Real.log x =
        ∑' n : ℕ,
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) ∧
    (∀ x : ℝ, |x - 1| < 1 →
      Summable
        (fun n : ℕ =>
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))) ∧
    (∀ x : ℝ, 1 < |x - 1| →
      ¬Summable
        (fun n : ℕ =>
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hx_left, hx_right⟩
    have h_abs : |x| < 1 := by
      exact (abs_lt).2 ⟨hx_left, hx_right⟩
    have hHasSum := Real.hasSum_pow_div_log_of_abs_lt_one h_abs
    have hTsum : (∑' n : ℕ, x ^ (n + 1) / (↑n + 1)) = -Real.log (1 - x) := hHasSum.tsum_eq
    calc
      Real.log (1 - x) = -(-Real.log (1 - x)) := by ring
      _ = -∑' n : ℕ, x ^ (n + 1) / (↑n + 1) := by rw [← hTsum]
      _ = -∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by simp [Nat.cast_add, Nat.cast_one]
  · simpa using (analyticAt_log (x := (1 : ℝ)) (by norm_num : (0 : ℝ) < 1))
  · intro x hx
    exact (Real.log_eq_tsum_center_one_and_summable hx).1
  · intro x hx
    have hxAbs := (abs_lt.mp hx)
    have hx0 : 0 < x := by linarith [hxAbs.1]
    have hx2 : x < 2 := by linarith [hxAbs.2]
    exact (Real.log_eq_tsum_center_one_and_summable ⟨hx0, hx2⟩).2
  · intro x hx
    exact Real.not_summable_logSeries_of_one_lt_abs_sub_one hx

/-- Helper for Proposition 4.5.2: under Lean's default unconditional `Summable`
semantics on `ℕ`, the asserted `tsum = log 2` identity cannot hold. -/
lemma helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional :
    ¬ ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  intro hEq
  have hLogTwoEqZero : Real.log 2 = 0 :=
    hEq.symm.trans (tsum_eq_zero_of_not_summable Real.not_summable_alternating_harmonic)
  exact (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hLogTwoEqZero

/-- Helper for Proposition 4.5.2: under Lean's default unconditional
`Summable` semantics on `ℕ`, both asserted claims in the target conjunction are
blocked. -/
lemma helperForProposition_4_5_2_unconditional_obstructions :
    (¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))) ∧
    ¬ ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  refine ⟨
    Real.not_summable_alternating_harmonic,
    helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional
  ⟩

/- Proposition 4.5.2: the alternating harmonic series converges to `ln(2)`,
encoded as convergence of ordered partial sums. -/
#check (Real.tendsto_sum_range_alternating_harmonic :
  Filter.Tendsto
    (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))
    Filter.atTop (nhds (Real.log 2)))


end Section05
end Chap04
