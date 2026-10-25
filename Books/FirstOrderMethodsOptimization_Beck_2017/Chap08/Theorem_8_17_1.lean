module

public import ReasLib.Analysis.MetricSpace.DistanceToSets

@[expose] public section

universe u

section

variable {E : Type u} [PseudoMetricSpace E]
variable (x0 : E) (XStar : Set E) (Lf : ℝ) (hLf : 0 ≤ Lf)

/- Helper for Theorem 8.17.1: the numerator in the rate bound is nonnegative whenever `L_f` is
nonnegative. -/
#check (mul_nonneg hLf Metric.infDist_nonneg : 0 ≤ Lf * Metric.infDist x0 XStar)

end

/- Helper for Theorem 8.17.1: a rate bound `M / √(k + 1) ≤ ε` with `ε > 0` yields the equivalent
iteration lower bound after multiplying by the positive square root and squaring. -/
#check (iteration_count_lb_of_rate_bound :
  ∀ (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε),
    M / Real.sqrt ((k : ℝ) + 1) ≤ ε →
      M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ))

/- Helper for Theorem 8.17.1: the iteration lower bound implies the corresponding rate bound
after rewriting it as a squared inequality and taking square roots. -/
#check (rate_bound_of_iteration_count_lb :
  ∀ (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε),
    M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) →
      M / Real.sqrt ((k : ℝ) + 1) ≤ ε)

section

variable {E : Type u} [PseudoMetricSpace E]

/- The numerical rate bound `L_f d_{X^*}(x^0) / √(k + 1) ≤ ε` is equivalent to the corresponding
lower bound on the iteration index `k`, after squaring both sides. -/
#check (rate_bound_le_epsilon_iff_iteration_count_lb :
  ∀ (x0 : E) (XStar : Set E) (Lf ε : ℝ) (k : ℕ)
    (hLf : 0 ≤ Lf) (hε : 0 < ε),
    Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1) ≤ ε ↔
      Lf ^ (2 : ℕ) * Metric.infDist x0 XStar ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ))

end

section

variable {E : Type u} [PseudoMetricSpace E]
variable (x0 : E) (XStar : Set E) (fBest fOpt Lf ε : ℝ) (k : ℕ)
variable (h_rate : fBest - fOpt ≤ Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1))
variable (h_bound : Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1) ≤ ε)

/- Theorem 8.17.1: if the previously established projected-subgradient bound
`f_best - f_opt ≤ L_f d_{X^*}(x^0) / √(k + 1)` holds, then the sufficient condition
`L_f d_{X^*}(x^0) / √(k + 1) ≤ ε` implies `f_best - f_opt ≤ ε`. In particular, this yields the
usual `O(ε⁻²)` iteration estimate through the companion iteration-count inequality. -/
#check (le_trans h_rate h_bound : fBest - fOpt ≤ ε)

end
