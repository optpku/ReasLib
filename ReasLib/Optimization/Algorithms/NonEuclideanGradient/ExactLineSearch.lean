/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Minimizer
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Descent

/-!
# Exact line search for non-Euclidean gradient descent

The exact line-search stepsizes minimize the objective over the
nonnegative ray from the current point in the chosen descent direction,
scaled by the dual norm of the derivative. An exact line-search schedule
requires the reciprocal curvature at each iterate to be such a minimizer.

For a globally `L_f`-smooth objective with `L_f > 0`, comparison with
the trial stepsize `1 / L_f` gives sufficient decrease of at least
`1 / (2 L_f)` times the squared dual norm.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact line search stepsizes along the non-Euclidean descent ray
`α ↦ x - α ‖f'(x)‖ xDagger`. -/
def non_euclidean_exact_line_search_stepsizes
    (f : E → ℝ) (x xDagger : E) : Set ℝ :=
  constrained_problem_solutions
    (fun t ↦ f (x - (t * ‖fderiv ℝ f x‖) • xDagger))
    (Set.Ici (0 : ℝ))

-- Proof sketch: unfold `non_euclidean_exact_line_search_stepsizes`; membership is definitionally
-- the conjunction of nonnegativity and minimality of the one-dimensional line-search objective.
/-- A scalar belongs to the non-Euclidean exact line search set exactly when it is nonnegative and
minimizes the descent objective along the chosen non-Euclidean ray. -/
@[simp] theorem mem_non_euclidean_exact_line_search_stepsizes_iff
    {f : E → ℝ} {x xDagger : E} {α : ℝ} :
    α ∈ non_euclidean_exact_line_search_stepsizes f x xDagger ↔
      0 ≤ α ∧
        IsMinOn
          (fun t ↦ f (x - (t * ‖fderiv ℝ f x‖) • xDagger))
          (Set.Ici (0 : ℝ)) α := by
  simp [non_euclidean_exact_line_search_stepsizes]

/-- The exact line search rule requires that at every iteration `k`, the reciprocal
curvature estimate `1 / L_k` belongs to the exact line-search set along the chosen
non-Euclidean descent ray at `x^k`. -/
def uses_non_euclidean_exact_line_search_stepsize_rule
    (f : E → ℝ) (x : ℕ → E) (L : ℕ → PosReal) (xDagger : ℕ → E) : Prop :=
  ∀ k : ℕ, (1 / (L k : ℝ)) ∈ non_euclidean_exact_line_search_stepsizes f (x k) (xDagger k)

variable {f : E → ℝ} {Lf : NNReal}
variable (hf : is_l_smooth_on f Set.univ Lf)
variable {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}

-- Proof sketch: compare the exact minimizing stepsize with the candidate `1 / L_f`, use the
-- one-step decrease bound from global `L_f`-smoothness at that comparison step, and conclude by
-- minimality of the chosen exact-line-search parameter.
/-- For a globally `L_f`-smooth objective with `L_f > 0`, if each reciprocal curvature
`1 / L_k` minimizes the objective along the non-Euclidean primal-counterpart ray, then
the objective drop at each step is at least `1 / (2 L_f)` times the squared dual norm. -/
theorem non_euclidean_gradient_exact_line_search_sufficient_decrease
    (hf : is_l_smooth_on f Set.univ Lf)
    (hstep :
      ∀ k : ℕ,
        x (k + 1) =
          x k -
            (‖fderiv ℝ f (x k)‖ / (L k : ℝ)) • xDagger k)
    (hDagger :
      ∀ k : ℕ,
        xDagger k ∈ primalCounterparts (fderiv ℝ f (x k)))
    (hLf : 0 < (Lf : ℝ))
    (hsearch : uses_non_euclidean_exact_line_search_stepsize_rule f x L xDagger)
    (k : ℕ) :
    f (x k) - f (x (k + 1)) ≥
      (1 / (2 * (Lf : ℝ))) * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
  let residual : ℝ := ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)
  have hsearchk :
      (1 / (L k : ℝ)) ∈
        non_euclidean_exact_line_search_stepsizes f (x k) (xDagger k) :=
    hsearch k
  have hmin :
      IsMinOn
        (fun t ↦ f (x k - (t * ‖fderiv ℝ f (x k)‖) • xDagger k))
        (Set.Ici (0 : ℝ))
        (1 / (L k : ℝ)) := by
    -- The exact-line-search rule records minimality over the nonnegative ray.
    exact (mem_non_euclidean_exact_line_search_stepsizes_iff.mp hsearchk).2
  rw [isMinOn_iff] at hmin
  have hcandidate_nonneg : 0 ≤ 1 / (Lf : ℝ) := by
    exact one_div_nonneg.mpr hLf.le
  have hcompare :
      f (x k - ((1 / (L k : ℝ)) * ‖fderiv ℝ f (x k)‖) • xDagger k) ≤
        f (x k - ((1 / (Lf : ℝ)) * ‖fderiv ℝ f (x k)‖) • xDagger k) := by
    -- Minimality lets us compare the chosen step with the feasible candidate `1 / L_f`.
    exact hmin (1 / (Lf : ℝ)) (by simpa using hcandidate_nonneg)
  have hstepk :
      x (k + 1) =
        x k - ((1 / (L k : ℝ)) * ‖fderiv ℝ f (x k)‖) • xDagger k := by
    -- Rewriting the update factor `‖f'(x^k)‖ / L_k` as `(1 / L_k) ‖f'(x^k)‖` matches the
    -- exact-line-search ray parameterization.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hstep k
  have hcompare_step :
      f (x (k + 1)) ≤
        f (x k - ((1 / (Lf : ℝ)) * ‖fderiv ℝ f (x k)‖) • xDagger k) := by
    -- Rewriting the minimizing parameter `1 / L_k` recovers the actual iterate `x^(k+1)`.
    simpa [hstepk] using hcompare
  let LfPos : PosReal := ⟨(Lf : ℝ), hLf⟩
  have hcandidate_decrease :
      f (x k - ((1 / (Lf : ℝ)) * ‖fderiv ℝ f (x k)‖) • xDagger k) ≤
        f (x k) - ((((Lf : ℝ) - (Lf : ℝ) / 2) / (Lf : ℝ) ^ (2 : ℕ)) * residual) := by
    -- The one-step decrease bound at the comparison curvature `L = L_f` bounds the candidate objective value.
    simpa [LfPos, residual, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using
      non_euclidean_gradient_method_sufficient_decrease
        hf (x k) LfPos (xDagger k) (hDagger k)
  have hcoeff :
      (((Lf : ℝ) - (Lf : ℝ) / 2) / (Lf : ℝ) ^ (2 : ℕ)) =
        1 / (2 * (Lf : ℝ)) := by
    have hLf_ne : (Lf : ℝ) ≠ 0 := ne_of_gt hLf
    field_simp [pow_two, hLf_ne]
    ring
  have hdecrease :
      f (x (k + 1)) ≤ f (x k) - (1 / (2 * (Lf : ℝ))) * residual := by
    -- Combine the line-search comparison with the candidate decrease bound.
    rw [← hcoeff]
    exact le_trans hcompare_step hcandidate_decrease
  -- Rearranging finishes the exact-line-search branch.
  linarith
