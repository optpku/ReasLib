/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Optimization.Algorithms.ProximalGradient.Backtracking
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.ProximalGradient
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Descent
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Backtracking for non-Euclidean gradient methods

The smooth gradient rule takes the first geometric curvature trial whose
step decreases the objective by at least `(γ / L) ‖f'(x)‖_*²`. Global
smoothness bounds the accepted curvature and gives a uniform decrease
coefficient. The composite proximal-gradient rule starts its geometric
trials at the previous curvature and accepts when an admissible proximal
step satisfies the quadratic upper-model inequality for the smooth term.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The B4 acceptance test accepts a trial curvature `L` at the current point `x` with chosen
primal counterpart `xDagger` exactly when the objective decrease produced by the trial point is at
least `(γ / L) ‖f'(x)‖_*²`. -/
def non_euclidean_gradient_backtracking_B4_accepts
    (f : E → ℝ) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (L : PosReal) (x xDagger : E) : Prop :=
  let xNext := x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger
  f x - f xNext ≥
    (γ : ℝ) / (L : ℝ) * ‖fderiv ℝ f x‖ ^ (2 : ℕ)

/-- The B4 acceptance predicate is exactly the displayed sufficient-decrease inequality for the
trial curvature `L`. -/
theorem non_euclidean_gradient_backtracking_B4_accepts_iff
    (f : E → ℝ) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (L : PosReal) (x xDagger : E) :
    non_euclidean_gradient_backtracking_B4_accepts f γ L x xDagger ↔
      let xNext := x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger
      f x - f xNext ≥
        (γ : ℝ) / (L : ℝ) * ‖fderiv ℝ f x‖ ^ (2 : ℕ) :=
  Iff.rfl

/-- An index is a valid accepted-and-minimal geometric backtracking index when `f` is
differentiable at `x`, the chosen direction `xDagger` belongs to the primal counterpart set of
the derivative at `x`, the trial curvature `s η^i` satisfies the B4 sufficient-decrease test, and
every earlier geometric trial fails that test. -/
class is_backtracking_procedure_B4_index
    (f : E → ℝ) (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (x xDagger : E) (i : ℕ) : Prop where
  differentiableAt : DifferentiableAt ℝ f x
  counterpart_mem : xDagger ∈ primalCounterparts (fderiv ℝ f x)
  accepts :
    non_euclidean_gradient_backtracking_B4_accepts f γ
      (proximal_gradient_backtracking_trial_stepsize s η i) x xDagger
  minimal (j : ℕ) (hj : j < i) :
    ¬ non_euclidean_gradient_backtracking_B4_accepts f γ
        (proximal_gradient_backtracking_trial_stepsize s η j) x xDagger

/-- An accepted B4 backtracking index yields the corresponding acceptance fact as a `Fact`
instance. -/
instance is_backtracking_procedure_B4_index_accepts_fact
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    [h : is_backtracking_procedure_B4_index f s γ η x xDagger i] :
    Fact
      (non_euclidean_gradient_backtracking_B4_accepts f γ
        (proximal_gradient_backtracking_trial_stepsize s η i) x xDagger) :=
  ⟨h.accepts⟩

/-- A valid B4 backtracking index records differentiability of `f` at the current iterate `x`. -/
theorem is_backtracking_procedure_B4_index_differentiableAt
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    DifferentiableAt ℝ f x :=
  hi.differentiableAt

/-- A valid B4 backtracking index records that the chosen direction belongs to
`Λ_{f'(x)}`. -/
theorem is_backtracking_procedure_B4_index_counterpart_mem
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    xDagger ∈ primalCounterparts (fderiv ℝ f x) :=
  hi.counterpart_mem

/-- A valid B4 backtracking index has an accepted trial curvature `s η^i`. -/
theorem is_backtracking_procedure_B4_index_accepts
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    non_euclidean_gradient_backtracking_B4_accepts
      f γ (proximal_gradient_backtracking_trial_stepsize s η i) x xDagger :=
  hi.accepts

/-- A valid B4 backtracking index is minimal among the accepted geometric trials based on `s`. -/
theorem is_backtracking_procedure_B4_index_minimal
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i j : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i)
    (hj : j < i) :
    ¬ non_euclidean_gradient_backtracking_B4_accepts
        f γ (proximal_gradient_backtracking_trial_stepsize s η j) x xDagger :=
  hi.minimal j hj

/-- A trajectory uses backtracking procedure B4 when, at every iteration `k`, the accepted
curvature estimate `L_k` is the first accepted geometric trial `s η^{i_k}` at the current
iterate `x^k` and chosen primal counterpart `xDagger^k`. -/
def uses_non_euclidean_backtracking_B4_rule
    (f : E → ℝ) (x : ℕ → E) (L : ℕ → PosReal) (xDagger : ℕ → E)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor) : Prop :=
  ∀ k : ℕ, ∃ i : ℕ,
    is_backtracking_procedure_B4_index f s γ η (x k) (xDagger k) i ∧
      L k = proximal_gradient_backtracking_trial_stepsize s η i

-- Proof sketch: specialize `uses_non_euclidean_backtracking_B4_rule` at iteration `k`; the
-- chosen index carries the acceptance fact as its `accepts` field, and the defining equality
-- identifies the actual curvature estimate `L_k` with that accepted trial.
/-- Under backtracking procedure B4, the chosen curvature estimate `L_k` satisfies the B4
acceptance inequality at the iterate `x^k` with chosen primal counterpart `xDagger^k`. -/
theorem uses_non_euclidean_backtracking_B4_rule_accepts
    {f : E → ℝ} {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}
    {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : uses_non_euclidean_backtracking_B4_rule f x L xDagger s γ η)
    (k : ℕ) :
    non_euclidean_gradient_backtracking_B4_accepts
      f γ (L k) (x k) (xDagger k) := by
  rcases hrule k with ⟨i, hi, hLk⟩
  simpa [hLk] using is_backtracking_procedure_B4_index_accepts hi

namespace NonEuclideanGradient.B4

/-- For a globally `L_f`-smooth objective and a primal-counterpart direction, any trial
curvature at least `L_f / (2 * (1 - γ))` satisfies the B4 acceptance test. -/
theorem accepts_of_threshold_le
    {f : E → ℝ} {Lf : NNReal} (hf : is_l_smooth_on f Set.univ Lf)
    (γ : ProximalGradientBacktrackingDecreaseFraction)
    (L : PosReal) {x xDagger : E}
    (hDagger : xDagger ∈ primalCounterparts (fderiv ℝ f x))
    (hthreshold : (Lf : ℝ) / (2 * (1 - (γ : ℝ))) ≤ (L : ℝ)) :
    non_euclidean_gradient_backtracking_B4_accepts f γ L x xDagger := by
  let residual : ℝ := ‖fderiv ℝ f x‖ ^ (2 : ℕ)
  -- The one-step descent estimate supplies the one-step decrease with the trial curvature `L`.
  have hdecrease :
      f (x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger) ≤
        f x - (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ)) * residual := by
    simpa [residual] using
      non_euclidean_gradient_method_sufficient_decrease hf x L xDagger hDagger
  have hresidual_nonneg : 0 ≤ residual := by
    -- The squared dual norm is nonnegative.
    dsimp [residual]
    positivity
  have hL_pos : 0 < (L : ℝ) := L.2
  have hL_sq_nonneg : 0 ≤ (L : ℝ) ^ (2 : ℕ) := by
    positivity
  have hdenom_pos : 0 < 2 * (1 - (γ : ℝ)) := by
    nlinarith [γ.2]
  have hlinear :
      (γ : ℝ) * (L : ℝ) ≤ (L : ℝ) - (Lf : ℝ) / 2 := by
    have hthreshold_mul : (Lf : ℝ) ≤ (L : ℝ) * (2 * (1 - (γ : ℝ))) := by
      exact (div_le_iff₀ hdenom_pos).1 hthreshold
    -- This is the B4 threshold inequality rewritten into linear form.
    nlinarith
  have hdiv :
      ((γ : ℝ) * (L : ℝ)) / (L : ℝ) ^ (2 : ℕ) ≤
        ((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) := by
    exact div_le_div_of_nonneg_right hlinear hL_sq_nonneg
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hleft :
      ((γ : ℝ) * (L : ℝ)) / (L : ℝ) ^ (2 : ℕ) = (γ : ℝ) / (L : ℝ) := by
    field_simp [pow_two, hL_ne]
  have hcoeff :
      (γ : ℝ) / (L : ℝ) ≤
        ((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) := by
    -- Rewriting the left side through the common denominator `L^2` exposes monotonicity.
    rw [← hleft]
    exact hdiv
  have hscaled :
      ((γ : ℝ) / (L : ℝ)) * residual ≤
        (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ)) * residual := by
    exact mul_le_mul_of_nonneg_right hcoeff hresidual_nonneg
  have hdrop :
      (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ)) * residual ≤
        f x - f (x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger) := by
    linarith
  -- Combining the coefficient comparison with the one-step decrease yields the B4 acceptance inequality.
  simpa [non_euclidean_gradient_backtracking_B4_accepts, residual] using
    le_trans hscaled hdrop

-- If the initial trial is accepted, its curvature equals `s`. Otherwise minimality forces
-- the preceding trial below the acceptance threshold `L_f / (2 (1 - γ))`. Its successor
-- is obtained by multiplying by `η`.
/-- Under global `L_f`-smoothness, the trial curvature accepted by backtracking procedure B4 is
bounded by `max {s, η L_f / (2 (1 - γ))}`. -/
theorem trial_le_max
    {f : E → ℝ} {Lf : NNReal} (hf : is_l_smooth_on f Set.univ Lf)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    (proximal_gradient_backtracking_trial_stepsize s η i : ℝ) ≤
      max (s : ℝ)
        (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
  cases i with
  | zero =>
      -- The initial accepted trial is exactly the starting curvature `s`.
      simpa [proximal_gradient_backtracking_trial_stepsize_coe] using
        (le_max_left (s : ℝ)
          (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))
  | succ n =>
      -- Minimality forces the previous geometric trial to be rejected.
      have hreject :
          ¬ non_euclidean_gradient_backtracking_B4_accepts
            f γ (proximal_gradient_backtracking_trial_stepsize s η n) x xDagger :=
        is_backtracking_procedure_B4_index_minimal hi (Nat.lt_succ_self n)
      have htrial_lt_threshold :
          (proximal_gradient_backtracking_trial_stepsize s η n : ℝ) <
            (Lf : ℝ) / (2 * (1 - (γ : ℝ))) := by
        refine lt_of_not_ge fun hge ↦ ?_
        exact hreject <|
          accepts_of_threshold_le
            hf γ (proximal_gradient_backtracking_trial_stepsize s η n)
            (is_backtracking_procedure_B4_index_counterpart_mem hi) hge
      have hη_pos : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
      have hmul_lt :
          (η : ℝ) * (proximal_gradient_backtracking_trial_stepsize s η n : ℝ) <
            (η : ℝ) * ((Lf : ℝ) / (2 * (1 - (γ : ℝ)))) := by
        exact mul_lt_mul_of_pos_left htrial_lt_threshold hη_pos
      have hbound :
          (proximal_gradient_backtracking_trial_stepsize s η (n + 1) : ℝ) <
            (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
        -- Consecutive trial curvatures differ by the geometric growth factor `η`.
        rw [ProximalGradient.Backtracking.trial_succ_coe]
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul_lt
      exact le_trans (le_of_lt hbound) (le_max_right (s : ℝ)
        (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))

/-- The uniform B4 decrease coefficient obtained by dividing `γ` by the upper bound on
the first accepted trial curvature. -/
private abbrev backtracking_B4_sufficient_decrease_coeff
    (Lf : NNReal) (s : PosReal)
    (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor) : ℝ :=
  (γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))

variable {f : E → ℝ} {Lf : NNReal}
variable (hf : is_l_smooth_on f Set.univ Lf)
variable {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}

-- Proof sketch: use the inequality at the accepted trial and its uniform curvature bound.
/-- For a globally `L_f`-smooth objective, non-Euclidean gradient steps with curvature
chosen by B4 backtracking satisfy sufficient decrease with coefficient
`γ / max {s, η L_f / (2 (1 - γ))}` multiplying the squared dual norm. -/
theorem sufficient_decrease
    (hf : is_l_smooth_on f Set.univ Lf)
    (hstep :
      ∀ k : ℕ,
        x (k + 1) =
          x k -
            (‖fderiv ℝ f (x k)‖ / (L k : ℝ)) • xDagger k)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB4 : uses_non_euclidean_backtracking_B4_rule f x L xDagger s γ η)
    (k : ℕ) :
    f (x k) - f (x (k + 1)) ≥
      ((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))) *
        ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
  rcases hB4 k with ⟨i, hi, hLk⟩
  let residual : ℝ := ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)
  have hstepk :
      x (k + 1) =
        x k -
          (‖fderiv ℝ f (x k)‖ /
            (proximal_gradient_backtracking_trial_stepsize s η i : ℝ)) • xDagger k := by
    -- Rewriting the update with the accepted trial identifies the concrete B4 step.
    simpa [hLk] using hstep k
  have haccept :
      (γ : ℝ) / (L k : ℝ) * residual ≤ f (x k) - f (x (k + 1)) := by
    -- The accepted B4 trial gives the raw sufficient-decrease inequality at iteration `k`.
    simpa [non_euclidean_gradient_backtracking_B4_accepts, hLk, hstepk, residual] using
      is_backtracking_procedure_B4_index_accepts hi
  have hL_upper :
      (L k : ℝ) ≤
        max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
    -- The accepted trial curvature is uniformly bounded by the maximum of the initial and scaled threshold curvatures.
    simpa [hLk] using
      trial_le_max
        hf s γ η hi
  have hγ_nonneg : 0 ≤ (γ : ℝ) := le_of_lt γ.1.2
  have hmax_pos :
      0 < max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
    exact lt_of_lt_of_le s.2 (le_max_left (s : ℝ)
      (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))
  have hcoeff :
      backtracking_B4_sufficient_decrease_coeff Lf s γ η ≤ (γ : ℝ) / (L k : ℝ) := by
    -- Replacing `L_k` by its uniform upper bound yields the branch coefficient.
    dsimp [backtracking_B4_sufficient_decrease_coeff]
    have hinv :
        (max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))⁻¹ ≤
          ((L k : ℝ))⁻¹ := by
      exact (inv_le_inv₀ hmax_pos (L k).2).2 hL_upper
    have hmul :
        (γ : ℝ) * (max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))⁻¹ ≤
          (γ : ℝ) * ((L k : ℝ))⁻¹ := by
      exact mul_le_mul_of_nonneg_left hinv hγ_nonneg
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hresidual_nonneg : 0 ≤ residual := by
    -- The squared dual norm is nonnegative.
    dsimp [residual]
    positivity
  have hscaled :
      backtracking_B4_sufficient_decrease_coeff Lf s γ η * residual ≤
        (γ : ℝ) / (L k : ℝ) * residual := by
    exact mul_le_mul_of_nonneg_right hcoeff hresidual_nonneg
  -- Chain the coefficient comparison with the accepted-trial decrease estimate.
  exact le_trans hscaled haccept

end NonEuclideanGradient.B4

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The B5 acceptance test accepts a trial curvature `L` at the current iterate `xk` exactly when
there exists an admissible non-Euclidean proximal-gradient step at `(xk, L)` whose next
iterate satisfies the quadratic upper-model inequality for `f`. -/
def non_euclidean_proximal_gradient_backtracking_B5_accepts
    (f g ω : E → EReal) (L : PosReal) (xk : E) : Prop :=
  ∃ xNext : E,
    non_euclidean_proximal_gradient_step f g ω xk L xNext ∧
      f xNext ≤
        f xk +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
            ((L : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal)

/-- The B5 acceptance predicate is exactly the displayed inequality
for some admissible non-Euclidean proximal-gradient step at `(xk, L)`. -/
@[simp] theorem non_euclidean_proximal_gradient_backtracking_B5_accepts_iff
    (f g ω : E → EReal) (L : PosReal) (xk : E) :
    non_euclidean_proximal_gradient_backtracking_B5_accepts f g ω L xk ↔
      ∃ xNext : E,
        non_euclidean_proximal_gradient_step f g ω xk L xNext ∧
        f xNext ≤
          f xk +
            ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
              ((L : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal) :=
  Iff.rfl

/-- A trial index `i` is valid for B5 at `xk` when the geometric trial `LPrev η^i` is the first
trial curvature satisfying the B5 acceptance inequality. -/
class IsBacktrackingProcedureB5Index
    (f g ω : E → EReal) (LPrev : PosReal)
    (η : ProximalGradientBacktrackingGrowthFactor) (xk : E) (i : ℕ) : Prop where
  accepts :
    non_euclidean_proximal_gradient_backtracking_B5_accepts
      f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η i) xk
  minimal (j : ℕ) (hj : j < i) :
    ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
        f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η j) xk

namespace IsBacktrackingProcedureB5Index

/-- An accepted geometric trial and rejection of every strictly earlier trial certify that
the given index is the first accepted index at `xk`. -/
instance ofFacts
    (f g ω : E → EReal) (LPrev : PosReal)
    (η : ProximalGradientBacktrackingGrowthFactor) (xk : E) (i : ℕ)
    [haccept : Fact (non_euclidean_proximal_gradient_backtracking_B5_accepts
      f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η i) xk)]
    [hminimal : Fact (∀ j : ℕ, j < i →
      ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
        f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η j) xk)] :
    IsBacktrackingProcedureB5Index f g ω LPrev η xk i :=
  ⟨haccept.out, hminimal.out⟩

/-- A valid B5 backtracking index records that `f` is differentiable at the current iterate
`xk`. -/
theorem differentiableAt
    (f g ω : E → EReal) {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    {xk : E} {i : ℕ} (hi : IsBacktrackingProcedureB5Index f g ω LPrev η xk i) :
    is_differentiable_at f xk := by
  rcases hi.accepts with ⟨xNext, hstep, _⟩
  exact hstep.differentiable_at

/-- A valid B5 backtracking index is minimal among the accepted geometric trials based on
`LPrev`. -/
theorem not_accepts_of_lt
    (f g ω : E → EReal)
    {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor} {xk : E} {i j : ℕ}
    (hi : IsBacktrackingProcedureB5Index f g ω LPrev η xk i)
    (hj : j < i) :
    ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
        f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η j) xk :=
  hi.minimal j hj

end IsBacktrackingProcedureB5Index

/-- A non-Euclidean proximal-gradient run uses backtracking procedure B5 with
parameters `(s, η)` when `L_{-1} = s` and, at every iteration `k`, the accepted curvature
estimate `L_k` is the first geometric trial `L_{k-1} η^{i_k}` for which some admissible
non-Euclidean proximal-gradient step `x⁺` from `x^k` satisfies the quadratic upper-model inequality
`f(x⁺) ≤ f(x^k) + ⟪∇ f(x^k), x⁺ - x^k⟫ + (L / 2) ‖x⁺ - x^k‖²`. -/
class UsesNonEuclideanProximalGradientBacktrackingB5Rule
    (f g ω : E → EReal) (x : ℕ → E) (L : ℕ → PosReal)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) : Prop where
  existsIndex (k : ℕ) :
    ∃ i : ℕ,
      IsBacktrackingProcedureB5Index
        f g ω (proximal_gradient_backtracking_B2_previous_stepsize s L k) η
        (x k) i ∧
      L k =
        proximal_gradient_backtracking_trial_stepsize
          (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i

/-- A trajectory satisfies B5 when, at every iteration, its curvature equals the geometric
trial at the first accepted index based on the previous curvature. -/
instance UsesNonEuclideanProximalGradientBacktrackingB5Rule.ofFacts
    (f g ω : E → EReal) (x : ℕ → E) (L : ℕ → PosReal)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    [hindex : Fact (∀ k : ℕ, ∃ i : ℕ,
      IsBacktrackingProcedureB5Index
        f g ω (proximal_gradient_backtracking_B2_previous_stepsize s L k) η
        (x k) i ∧
      L k = proximal_gradient_backtracking_trial_stepsize
        (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i)] :
    UsesNonEuclideanProximalGradientBacktrackingB5Rule f g ω x L s η :=
  ⟨hindex.out⟩

/-- Under B5, the current iterate `x^k` is a differentiability point of `f`. -/
theorem UsesNonEuclideanProximalGradientBacktrackingB5Rule.differentiableAt
    (f g ω : E → EReal) {x : ℕ → E} {L : ℕ → PosReal}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : UsesNonEuclideanProximalGradientBacktrackingB5Rule
      f g ω x L s η)
    (k : ℕ) :
    is_differentiable_at f (x k) := by
  rcases hrule.existsIndex k with ⟨i, hi, _⟩
  exact hi.differentiableAt f g ω

/-- Under B5, the chosen curvature estimate `L_k` satisfies the B5 acceptance inequality at
iteration `k`. -/
theorem UsesNonEuclideanProximalGradientBacktrackingB5Rule.accepts
    (f g ω : E → EReal) {x : ℕ → E} {L : ℕ → PosReal}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : UsesNonEuclideanProximalGradientBacktrackingB5Rule
      f g ω x L s η)
    (k : ℕ) :
    non_euclidean_proximal_gradient_backtracking_B5_accepts f g ω (L k) (x k) := by
  rcases hrule.existsIndex k with ⟨i, hi, hLk⟩
  simpa [hLk] using hi.accepts

end
