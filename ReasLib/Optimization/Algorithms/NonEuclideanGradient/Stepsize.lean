/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.ExactLineSearch
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Backtracking
public import ReasLib.Optimization.Algorithms.Stepsize.ProximalGradient

/-!
# Stepsize rules for non-Euclidean gradient descent

An admissible schedule uses constant curvature, B4 backtracking, or exact
line search. Each rule supplies a positive coefficient that bounds the
objective drop below by that coefficient times the squared dual norm
of the derivative.

For globally `L_f`-smooth objectives, fixed curvature `L̄ > L_f / 2`
gives the coefficient `(L̄ - L_f / 2) / L̄²`. Exact line search gives
`1 / (2 L_f)` when `L_f` is positive.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An admissible non-Euclidean gradient schedule and its sufficient-decrease coefficient `M`.
The schedule uses constant curvature, B4 backtracking, or exact line search. -/
def uses_non_euclidean_gradient_stepsize_rule
    (f : E → ℝ) (Lf : NNReal) (x : ℕ → E) (L : ℕ → PosReal) (xDagger : ℕ → E)
    (M : ℝ) : Prop :=
  (∃ barL : ProximalGradientConstantStepsizeParameter Lf,
      L = Function.const ℕ (barL : PosReal) ∧
        M = ((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) ∨
    (∃ s : PosReal, ∃ γ : ProximalGradientBacktrackingDecreaseFraction,
      ∃ η : ProximalGradientBacktrackingGrowthFactor,
        uses_non_euclidean_backtracking_B4_rule f x L xDagger s γ η ∧
          M = (γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))) ∨
    (0 < (Lf : ℝ) ∧
      uses_non_euclidean_exact_line_search_stepsize_rule f x L xDagger ∧
        M = 1 / (2 * (Lf : ℝ)))

/-- The sufficient-decrease coefficient M of a constant-curvature, B4 backtracking, or exact
line-search non-Euclidean gradient stepsize rule is strictly positive. -/
theorem uses_non_euclidean_gradient_stepsize_rule.parameter_pos
    {f : E → ℝ} {Lf : NNReal} {x : ℕ → E} {L : ℕ → PosReal}
    {xDagger : ℕ → E} {M : ℝ}
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf x L xDagger M) :
    0 < M := by
  -- Split the admissible stepsize owner into its three textbook branches.
  rcases hstepsize with hconst | hrest
  · rcases hconst with ⟨barL, _, rfl⟩
    -- In the constant branch, positivity comes from `barL > L_f / 2` and `barL^2 > 0`.
    have hnum : 0 < (barL : ℝ) - (Lf : ℝ) / 2 := by
      exact sub_pos.mpr barL.lower_bound
    have hden : 0 < (barL : ℝ) ^ (2 : ℕ) := by
      simpa [pow_two] using sq_pos_of_pos (PosReal.coe_pos (barL : PosReal))
    exact div_pos hnum hden
  · rcases hrest with hB4 | hexact
    · rcases hB4 with ⟨s, γ, η, _, rfl⟩
      -- In the backtracking branch, both the numerator `γ` and the `max` denominator are
      -- strictly positive.
      have hnum : 0 < (γ : ℝ) := γ.1.2
      have hden :
          0 <
            max (s : ℝ)
              (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
        exact lt_of_lt_of_le s.2 (le_max_left (s : ℝ)
          (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))
      exact div_pos hnum hden
    · rcases hexact with ⟨hLf, _, rfl⟩
      -- In the exact-line-search branch, the denominator is `2 L_f > 0`.
      have hden : 0 < 2 * (Lf : ℝ) := by
        positivity
      exact one_div_pos.mpr hden

/-- An exact line search schedule with positive smoothness bound `L_f` is an admissible
non-Euclidean gradient schedule with sufficient-decrease coefficient `1 / (2 L_f)`. -/
theorem uses_non_euclidean_exact_line_search_stepsize_rule.to_gradient_stepsize_rule
    {f : E → ℝ} {Lf : NNReal} {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}
    (hsearch : uses_non_euclidean_exact_line_search_stepsize_rule f x L xDagger)
    (hLf : 0 < (Lf : ℝ)) :
    uses_non_euclidean_gradient_stepsize_rule f Lf x L xDagger (1 / (2 * (Lf : ℝ))) := by
  exact Or.inr <| Or.inr ⟨hLf, hsearch, rfl⟩

variable {f : E → ℝ} {Lf : NNReal}
variable (hf : is_l_smooth_on f Set.univ Lf)
variable {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}

-- Proof sketch: rewrite `L k` as the constant parameter `barL`, apply the one-step decrease bound at the current
-- iterate with the chosen counterpart `xDagger k`, and then unfold the constant-case coefficient.
/-- For a globally `L_f`-smooth objective, non-Euclidean gradient steps with a fixed
curvature `barL > L_f / 2` and primal-counterpart directions have objective drop at least
`(barL - L_f / 2) / barL^2` times the squared dual norm. -/
theorem non_euclidean_gradient_constant_stepsize_sufficient_decrease
    (hf : is_l_smooth_on f Set.univ Lf)
    (hstep :
      ∀ k : ℕ,
        x (k + 1) =
          x k -
            (‖fderiv ℝ f (x k)‖ / (L k : ℝ)) • xDagger k)
    (hDagger :
      ∀ k : ℕ,
        xDagger k ∈ primalCounterparts (fderiv ℝ f (x k)))
    (barL : ProximalGradientConstantStepsizeParameter Lf)
    (hL : L = Function.const ℕ (barL : PosReal))
    (k : ℕ) :
    f (x k) - f (x (k + 1)) ≥
      (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
        ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
  have hstepk :
      x (k + 1) =
        x k - (‖fderiv ℝ f (x k)‖ / ((barL : PosReal) : ℝ)) • xDagger k := by
    -- The constant-rule hypothesis identifies the current curvature with `barL`.
    simpa [hL] using hstep k
  have hdecrease :
      f (x (k + 1)) ≤
        f (x k) -
          (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
            ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
    -- the one-step decrease bound applies directly at the current iterate with the chosen counterpart.
    simpa [hstepk] using
      non_euclidean_gradient_method_sufficient_decrease
        hf (x k) (barL : PosReal) (xDagger k) (hDagger k)
  -- Rearranging the one-step upper bound gives the desired decrease estimate.
  linarith

-- Proof sketch: use the one-step decrease bound in the constant-stepsize branch, applied to the trial point
-- `x k - (‖f'(x^k)‖ / L_k) • xDagger^k`. In the B4 branch, combine the accepted-trial
-- inequality from the `accepts` field of the B4
-- backtracking-index owner with the preceding uniform upper bound on `L_k`. In the
-- exact-line-search branch, compare the minimizing step size with `1 / L_f` and use
-- `L_f`-smoothness to bound the objective value of that comparison step; this branch keeps
-- `0 < L_f` as the branch hypothesis and states the coefficient directly as
-- `M = 1 / (2 L_f)`.
/-- If `f` is globally `L_f`-smooth and the iterates satisfy
`x^(k+1) = x^k - (‖f'(x^k)‖ / L_k) • xDagger^k`,
with `xDagger^k ∈ Λ_{f'(x^k)}`, and if the stepsizes are chosen either by a constant rule
`barL ∈ (L_f / 2, ∞)`, by backtracking procedure B4 with parameters `(s, γ, η)`, or by exact
line search with `0 < L_f`, then for every `k ≥ 0`,
`f(x^k) - f(x^(k+1)) ≥ M ‖f'(x^k)‖^2`, where
`M = ((barL : ℝ) - L_f / 2) / barL^2` in the constant case,
`M = γ / max {s, η L_f / (2 (1 - γ))}` in the B4 case, and
`M = 1 / (2 L_f)` in the exact-line-search case. -/
theorem non_euclidean_gradient_sufficient_decrease_by_stepsize_rule
    {f : E → ℝ} {Lf : NNReal} (hf : is_l_smooth_on f Set.univ Lf)
    (x : ℕ → E) (L : ℕ → PosReal) (xDagger : ℕ → E)
    (hstep :
      ∀ k : ℕ,
        x (k + 1) =
          x k -
            (‖fderiv ℝ f (x k)‖ / (L k : ℝ)) • xDagger k)
    (hDagger :
      ∀ k : ℕ,
        xDagger k ∈ primalCounterparts (fderiv ℝ f (x k)))
    {M : ℝ}
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf x L xDagger M)
    (k : ℕ) :
    f (x k) - f (x (k + 1)) ≥
      M * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
  rcases hstepsize with hconst | hrest
  · rcases hconst with ⟨barL, hL, rfl⟩
    -- The constant-stepsize branch is exactly the specialized one-step estimate.
    simpa using
      non_euclidean_gradient_constant_stepsize_sufficient_decrease
        hf hstep hDagger barL hL k
  · rcases hrest with hB4 | hexact
    · rcases hB4 with ⟨s, γ, η, hrule, rfl⟩
      -- The B4 branch uses acceptance plus the uniform upper bound on the chosen trial.
      exact NonEuclideanGradient.B4.sufficient_decrease
          hf hstep s γ η hrule k
    · rcases hexact with ⟨hLf, hsearch, rfl⟩
      -- The exact-line-search branch compares the minimizing step with the candidate `1 / L_f`.
      simpa using
        non_euclidean_gradient_exact_line_search_sufficient_decrease
          hf hstep hDagger hLf hsearch k
