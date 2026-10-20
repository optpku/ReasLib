module

public import Analysis2_Tao_2022.Chap04.section05_part1
public import ReasLib.Analysis.SpecialFunctions.FactorialSeries
public import ReasLib.Analysis.SpecialFunctions.SmoothTransition
public import ReasLib.Analysis.SpecialFunctions.ExponentialEquation
public import ReasLib.Analysis.SpecialFunctions.PolynomialExp
public import ReasLib.Analysis.SpecialFunctions.Pow
public import ReasLib.NumberTheory.Rational.Denominator
public import ReasLib.NumberTheory.Real.Exp

public section

section Chap04
section Section05

open scoped Topology

/- Helper for Proposition 4.5.3: each factorial-tail term is bounded by a geometric term. -/
#check (Real.inv_factorial_add_le_geometric :
    ∀ (n k : ℕ),
    (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
      ≤ ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k))

/- Helper for Proposition 4.5.3: the shifted factorial reciprocal tail is bounded
by a geometric sum equal to `2 / (n+1)!`. -/
#check (Real.tsum_factorial_tail_le_two_div_factorial_succ :
    ∀ (n : ℕ),
    (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
      ≤ (2 : ℝ) / ((n + 1).factorial : ℝ))

/- Helper for Proposition 4.5.3: the geometric upper bound is strictly below `1 / n!`
when `n ≥ 3`. -/
#check (Real.two_div_factorial_succ_lt_inv_factorial :
    ∀ (n : ℕ) (hn : 3 ≤ n),
    (2 : ℝ) / ((n + 1).factorial : ℝ) < (1 : ℝ) / (n.factorial : ℝ))

/- Proposition 4.5.3: for every integer `n ≥ 3`, the factorial tail sum satisfies
`0 < ∑' k : ℕ, 1 / (n + (k + 1))! < 1 / n!`. -/
#check (Real.factorial_tail_sum_pos_and_lt_inv_factorial :
    ∀ (n : ℕ) (hn : 3 ≤ n),
    0 < ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) ∧
      (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < (1 : ℝ) / (n.factorial : ℝ))

/- Helper for Proposition 4.5.4: after scaling the finite prefix by `n!`, one gets a natural-number cast. -/
#check (Real.factorial_mul_sum_inv_factorial_isNatCast :
    ∀ (n : ℕ),
    ∃ A : ℕ,
      (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ)) = (A : ℝ))

/- Helper for Proposition 4.5.4: scaling the factorial tail by `n!` yields a remainder in `(0,1)`. -/
#check (Real.factorial_mul_tsum_tail_pos_and_lt_one :
    ∀ (n : ℕ) (hn : 3 ≤ n),
    0 < (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) ∧
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < 1)

/- Proposition 4.5.4: for every integer `n ≥ 3`, the real number `n! * e`
is not an integer. -/
#check (Real.factorial_mul_exp_one_not_integer :
    ∀ (n : ℕ) (hn : 3 ≤ n),
    ¬ ∃ m : ℤ, (n.factorial : ℝ) * realEulerNumber = (m : ℝ))

/- Helper for Proposition 4.5.5: the cutoff definition coincides with
`expNegInvGlue`. -/
#check (expNegInvGlue.eq_cutoff :
    (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) = expNegInvGlue)

/-- Helper for Proposition 4.5.5: the obsolete bare-top encoding is the analytic
order and makes this conjunction inconsistent. The smooth cutoff theorem uses
instead the coerced infinite differentiability order from ℕ∞. -/
public lemma helperForProposition_4_5_5_target_conjunction_inconsistent :
    ¬ (let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
      ContDiff ℝ ⊤ f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0) := by
  intro h
  dsimp at h
  exact h.2.2 (h.1.contDiffAt.analyticAt)

/- Helper for Proposition 4.5.5: all iterated derivatives of the cutoff vanish
on the negative half-line. -/
#check (Real.iteratedDeriv_exp_cutoff_zero_on_Iio :
    ∀ k : ℕ,
      Set.EqOn
        (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0))
        (fun _ => (0 : ℝ))
        (Set.Iio (0 : ℝ)))

/- Helper for Proposition 4.5.5: smoothness forces every iterated derivative
of the cutoff to vanish at `0`. -/
#check (Real.iteratedDeriv_exp_cutoff_zero_at_zero :
    ∀ (hcont : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0)),
    ∀ k : ℕ,
      iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) 0 = 0)

/- Proposition 4.5.5: define `f : ℝ → ℝ` by
`f x = exp (-1 / x)` for `x > 0` and `f x = 0` for `x ≤ 0`.
Then `f` is smooth on `ℝ`, all derivatives vanish at `0`
(equivalently, for every integer `k ≥ 0`, `f^(k)(0) = 0`),
and `f` is not real analytic at `0`. -/
#check (Real.exp_cutoff_smooth_flat_not_analytic :
    let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0)

/- Helper for Proposition 4.5.6: the derivative of `log ∘ f` is constantly `1`. -/
#check (Real.deriv_log_eq_one_of_deriv_eq_self :
    ∀ {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x),
    ∀ x : ℝ, deriv (fun y : ℝ => Real.log (f y)) x = 1)

/- Helper for Proposition 4.5.6: `x ↦ log (f x) - x` is constant on `ℝ`. -/
#check (Real.log_sub_id_eq_log_zero_of_deriv_eq_self :
    ∀ {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x),
    ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0))

/- Helper for Proposition 4.5.6: the solution has the form `f x = f 0 * exp x`. -/
#check (Real.eq_mul_exp_of_log_sub_id_eq :
    ∀ {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hlog_const : ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0)),
    ∀ x : ℝ, f x = f 0 * Real.exp x)

/- Proposition 4.5.6: if `f : ℝ → (0, ∞)` is real analytic and satisfies
`f'(x) = f(x)` for all `x ∈ ℝ`, then there exists a constant `C > 0` such that
`f(x) = C e^x` for all `x ∈ ℝ`. -/
#check (Real.analytic_deriv_eq_self_exists_pos_const_mul_exp :
    ∀ {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_analytic : AnalyticOn ℝ f Set.univ)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x),
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, f x = C * Real.exp x)

/-- Proposition 4.5.7: for every natural number `m ≥ 1`,
`lim_{x→+∞} (exp x / x^m) = +∞`. This retains the textbook restriction on the exponent. -/
public theorem exp_div_pow_tendsto_atTop
    (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun x : ℝ => Real.exp x / x ^ m) Filter.atTop Filter.atTop := by
  simpa using Real.tendsto_exp_div_pow_atTop m

/- Helper for Proposition 4.5.8: the ratio `P(x) / exp(c x)` tends to `0` at `+∞`. -/
#check (Polynomial.tendsto_div_exp_mul_atTop :
    ∀ (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c),
    Filter.Tendsto (fun x : ℝ => P.eval x / Real.exp (c * x)) Filter.atTop (nhds 0))

/- Helper for Proposition 4.5.8: eventually, `|P(x)|` is strictly below `exp(c x)`. -/
#check (Polynomial.eventually_abs_lt_exp_mul :
    ∀ (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c),
    ∀ᶠ x : ℝ in Filter.atTop, |P.eval x| < Real.exp (c * x))

/- Proposition 4.5.8: if `P` is a real polynomial and `c > 0`, then there exists
`N : ℝ` such that for all real `x > N`, one has `exp (c x) > |P(x)|`. -/
#check (Polynomial.exp_mul_gt_abs_eventually :
    ∀ (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c),
    ∃ N : ℝ, ∀ x : ℝ, x > N → Real.exp (c * x) > |P.eval x|)

/- Proposition 4.5.9: define `f : (0,+∞) × ℝ → ℝ` by `f(x,y) = x^y`, where
`x^y = exp (y ln x)` for `x > 0` and `y ∈ ℝ`; then `f` is continuous on
`(0,+∞) × ℝ`. -/
#check (Real.continuous_rpow_Ioi_prod :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ p.2)))

/- Theorem 4.5.12: The number `e` is irrational. -/
#check (Real.irrational_exp_one :
    Irrational (Real.exp 1))

/- Theorem 4.5.13: The natural logarithm function `ln : (0,+∞) → ℝ`
is real analytic on `(0,+∞)`. -/
#check (_root_.analyticOn_log : AnalyticOn ℝ Real.log (Set.Ioi (0 : ℝ)))

end Section05
end Chap04
