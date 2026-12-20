/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Backtracking
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Iteration
public import ReasLib.Optimization.Algorithms.Stepsize.ProximalGradient
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
import ReasLib.Analysis.Calculus.LSmooth.UpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature schedules for non-Euclidean proximal gradient

The constant schedule uses the smoothness bound `L_f`. The backtracking
schedule takes the first geometric trial satisfying the quadratic upper
model, starting from the seed curvature and then from the previously
accepted value. The upper model holds at the actual successor under
either schedule. For the sublinear-rate rule the accepted curvatures
are bounded by `α L_f`, with `α = 1` for the constant schedule and
`α = max {η, s / L_f}` for growth factor `η` and seed `s`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

namespace NonEuclideanProximalGradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A non-Euclidean proximal-gradient stepsize schedule along `x` either uses the exact
curvature `L_f` at every iteration or follows B5 backtracking with a single positive seed
and a single growth factor. B5 selects the first accepted geometric trial from the seed
at iteration zero and from the previous curvature thereafter. -/
def ConstantOrB5Rule
    {g ω : E → EReal} (f : E → EReal) (Lf : NNReal)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (x : ℕ → E) (L : ℕ → PosReal) : Prop :=
  uses_proximal_gradient_Lf_stepsize_rule Lf L ∨
    ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      UsesNonEuclideanProximalGradientBacktrackingB5Rule f g ω x L s η

/-- The sublinear-rate stepsize rule pairs the constant schedule `L_k = L_f` with `α = 1`.
For B5 backtracking with seed `s` and growth factor `η`, it requires `0 < L_f` and
`α = max {η, s / L_f}`. -/
def SublinearRateRule
    {g ω : E → EReal} (f : E → EReal) (Lf : NNReal)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (x : ℕ → E) (L : ℕ → PosReal) (α : ℝ) : Prop :=
  (α = 1 ∧ uses_proximal_gradient_Lf_stepsize_rule Lf L) ∨
    ∃ _hLf : 0 < (Lf : ℝ), ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      α = max (η : ℝ) ((s : ℝ) / (Lf : ℝ)) ∧
        UsesNonEuclideanProximalGradientBacktrackingB5Rule f g ω x L s η

variable {f g ω : E → EReal} {Lf : NNReal}

/-- A non-Euclidean sublinear-rate stepsize schedule satisfies the underlying constant-or-B5
rule upon forgetting the rate constant `α`. -/
theorem SublinearRateRule.constantOrB5
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ}
    (hrule : SublinearRateRule f Lf hω x L α) :
    ConstantOrB5Rule f Lf hω x L := by
  rcases hrule with ⟨_, hLf_rule⟩ | ⟨_, s, η, _, hB5⟩
  · exact Or.inl hLf_rule
  · exact Or.inr ⟨s, η, hB5⟩

/-- The non-Euclidean sublinear-rate stepsize rule forces the smoothness constant `L_f`
to be positive. -/
theorem SublinearRateRule.lf_pos
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ}
    (hrule : SublinearRateRule f Lf hω x L α) :
    0 < (Lf : ℝ) := by
  rcases hrule with ⟨_, hLf_rule⟩ | ⟨hLf, _, _, _, _⟩
  · exact uses_proximal_gradient_Lf_stepsize_rule_lf_pos hLf_rule
  · exact hLf

/-- If `f.toReal` is smooth on the interior of the convex effective domain of `f`, and that
interior contains the effective domain of `g`, the constant-or-B5 stepsize rule satisfies
the B5 acceptance test at each iterate of a non-Euclidean proximal-gradient trajectory. -/
theorem ConstantOrB5Rule.accepts
    [hg_proper : IsProperExtendedRealFunction g] [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    [hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)]
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : ConstantOrB5Rule f Lf hω x L)
    (k : ℕ) :
    non_euclidean_proximal_gradient_backtracking_B5_accepts f g ω (L k) (x k) := by
  rcases hrule with hLf_rule | ⟨s, η, hB5⟩
  · -- In the constant-rule branch, the realized successor already satisfies the smooth upper model.
    have hdiff : is_differentiable_at f (x k) :=
      NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory_differentiable_at htraj k
    have hxk_int :
        x k ∈ interior (effective_domain f) :=
      NonEuclideanGradientMethod.trajectory_mem_interior_effective_domain
        hg_effective_domain_subset_interior_f_effective_domain htraj k
    have hxk1_int :
        x (k + 1) ∈ interior (effective_domain f) :=
      NonEuclideanGradientMethod.trajectory_mem_interior_effective_domain
        hg_effective_domain_subset_interior_f_effective_domain htraj (k + 1)
    have hdescent :
        (f (x (k + 1))).toReal ≤
          (f (x k)).toReal +
            inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
            ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) := by
      -- The smoothness descent inequality supplies the real-valued quadratic model on consecutive iterates.
      simpa [hLf_rule k, norm_sub_rev] using
        (is_l_smooth_on_descent_lemma
          hf_effective_domain_convex.interior
          hf_toReal_smooth_on_interior_effective_domain
          hxk_int
          hxk1_int)
    have hupper :
        f (x (k + 1)) ≤
          f (x k) +
            ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
              ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) :=
      non_euclidean_upper_model_of_toReal_le hdiff hxk1_int hdescent
    -- Repackage the realized successor into the canonical B5 acceptance predicate.
    refine (non_euclidean_proximal_gradient_backtracking_B5_accepts_iff f g ω (L k) (x k)).2 ?_
    exact ⟨x (k + 1), NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory_mem_step htraj k, hupper⟩
  · -- In the B5 branch, the owner already records acceptance at the chosen iterate and stepsize.
    simpa using UsesNonEuclideanProximalGradientBacktrackingB5Rule.accepts f g ω hB5 k

/-- Suppose the effective domain of `f` is convex, contains the effective domain of `g` in its
interior, and `f.toReal` is `L_f`-smooth there. Along a non-Euclidean proximal-gradient
trajectory with the constant-or-B5 stepsize rule, the quadratic model with curvature `L k`
at `x k` bounds `f` at the actual successor `x (k + 1)`. -/
theorem ConstantOrB5Rule.upper_model
    [hg_proper : IsProperExtendedRealFunction g] [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : ConstantOrB5Rule f Lf hω x L)
    (k : ℕ) :
    f (x (k + 1)) ≤
      f (x k) +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
          ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  have haccepts := ConstantOrB5Rule.accepts (hω := hω)
    hf_effective_domain_convex hg_effective_domain_subset_interior_f_effective_domain
    hf_toReal_smooth_on_interior_effective_domain htraj hrule k
  rcases (non_euclidean_proximal_gradient_backtracking_B5_accepts_iff f g ω (L k) (x k)).mp
      haccepts with ⟨xNext, hstepNext, hupperNext⟩
  have hxk := NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj k
  have hdiff :=
    NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory_differentiable_at htraj k
  have hstepSucc := NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory_mem_step htraj k
  have hxSucc :=
    NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj (k + 1)
  have hxNext_eff := hstepNext.mem_effective_domain hω hxk
  rcases @existsUnique_non_euclidean_proximal_gradient_step_mem_effectiveDomain
      E _ _ _ f g ω hg_proper hg_closed hg_convex hω (x k) (L k) hxk hdiff with
    ⟨xStar, _, huniqStar⟩
  have hxNext_eq : xNext = xStar := huniqStar xNext ⟨hstepNext, hxNext_eff⟩
  have hxSucc_eq : x (k + 1) = xStar := huniqStar (x (k + 1)) ⟨hstepSucc, hxSucc.1⟩
  simpa only [hxSucc_eq, hxNext_eq] using hupperNext

end NonEuclideanProximalGradient

namespace IsConvexCompositeSmoothMinimizationProblem

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g ω : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

/-- The constant-or-B5 stepsize rule using the objective and smoothness bound of a
convex composite smooth minimization problem and the specified unit Bregman potential. -/
abbrev ConstantOrBacktrackingB5StepsizeRule
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (x : ℕ → E) (L : ℕ → PosReal) : Prop :=
  NonEuclideanProximalGradient.ConstantOrB5Rule f Lf hω x L

/-- The non-Euclidean sublinear-rate rule with rate constant `α`, using the objective and
smoothness bound of a convex composite smooth minimization problem and the specified unit
Bregman potential. -/
abbrev NonEuclideanSublinearRateStepsizeRule
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (x : ℕ → E) (L : ℕ → PosReal) (α : ℝ) : Prop :=
  NonEuclideanProximalGradient.SublinearRateRule f Lf hω x L α

/-- A non-Euclidean sublinear-rate schedule for a convex composite smooth minimization
problem satisfies the constant-or-B5 stepsize rule for the same problem. -/
theorem sublinearRateStepsizeRule_constantOrBacktrackingB5
    {hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)}
    {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ}
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α) :
    hproblem.ConstantOrBacktrackingB5StepsizeRule hω x L :=
  NonEuclideanProximalGradient.SublinearRateRule.constantOrB5 hω hrule

/-- A non-Euclidean sublinear-rate schedule for a convex composite smooth minimization
problem forces the problem's smoothness bound `L_f` to be positive. -/
theorem sublinearRateStepsizeRule_lf_pos_of_nonEuclidean
    {hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)}
    {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ}
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α) :
    0 < (Lf : ℝ) :=
  NonEuclideanProximalGradient.SublinearRateRule.lf_pos hω hrule

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g ω : E → EReal} {Lf : NNReal} {XStar : Set E} {FOpt : ℝ}

/-- For a convex composite smooth minimization problem, the constant-or-B5 stepsize rule
with a unit Bregman potential gives the quadratic upper bound for `f` at each successor
of a non-Euclidean proximal-gradient trajectory. -/
theorem upper_model_of_constantOrBacktrackingB5Rule
    [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : NonEuclideanGradientMethod.is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.ConstantOrBacktrackingB5StepsizeRule hω x L)
    (k : ℕ) :
    f (x (k + 1)) ≤
      f (x k) +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
          ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  exact NonEuclideanProximalGradient.ConstantOrB5Rule.upper_model
    (hg_proper := hproblem.g_proper)
    (hg_closed := hproblem.g_lowerSemicontinuousFact)
    (hg_convex := hproblem.g_convexFact)
    hproblem.f_effective_domain_convex
    hproblem.g_effective_domain_subset_interior_f_effective_domain
    hproblem.f_toReal_smooth_on_interior_effective_domain hω htraj hrule k

end IsConvexCompositeSmoothMinimizationProblem

namespace NonEuclideanProximalGradient

open NonEuclideanGradientMethod

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g ω : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ}

omit hproblem in
/-- Every trial curvature at least `Lf` passes the B5 upper-model test at the current
non-Euclidean proximal-gradient iterate. -/
theorem B5.accepts_of_lf_le
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    [hg_proper : IsProperExtendedRealFunction g]
    [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    [hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)]
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (n : ℕ) (Lbar : PosReal) (hLbar : (Lf : ℝ) ≤ (Lbar : ℝ)) :
    non_euclidean_proximal_gradient_backtracking_B5_accepts f g ω Lbar (x n) := by
  have hxn := is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj n
  have hxng := hxn.1
  have hdiff := is_non_euclidean_proximal_gradient_trajectory_differentiable_at htraj n
  rcases @existsUnique_non_euclidean_proximal_gradient_step_mem_effectiveDomain
      E _ _ _ f g ω hg_proper hg_closed hg_convex hω (x n) Lbar hxn hdiff with
    ⟨xNext, hxNext, _⟩
  have hstep : non_euclidean_proximal_gradient_step f g ω (x n) Lbar xNext := hxNext.1
  have hxNextg :
      xNext ∈ effective_domain g := by
    exact hxNext.2
  have hxn_int :
      x n ∈ interior (effective_domain f) :=
    hproblem.g_effective_domain_subset_interior_f_effective_domain hxng
  have hxNext_int :
      xNext ∈ interior (effective_domain f) :=
    hproblem.g_effective_domain_subset_interior_f_effective_domain hxNextg
  have hdescentLf :
      (f xNext).toReal ≤
        (f (x n)).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (xNext - x n) +
          ((Lf : ℝ) / 2) * ‖xNext - x n‖ ^ (2 : ℕ) := by
    simpa [norm_sub_rev] using
      (is_l_smooth_on_descent_lemma
        hproblem.f_effective_domain_convex.interior
        hproblem.f_toReal_smooth_on_interior_effective_domain
        hxn_int
        hxNext_int)
  have hdescentLbar :
      (f xNext).toReal ≤
        (f (x n)).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (xNext - x n) +
          ((Lbar : ℝ) / 2) * ‖xNext - x n‖ ^ (2 : ℕ) := by
    have hnorm_nonneg : 0 ≤ ‖xNext - x n‖ ^ (2 : ℕ) := by
      positivity
    nlinarith
  have hupper :
      f xNext ≤
        f (x n) +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (xNext - x n) +
            ((Lbar : ℝ) / 2) * ‖xNext - x n‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    non_euclidean_upper_model_of_toReal_le hdiff hxNext_int hdescentLbar
  refine (non_euclidean_proximal_gradient_backtracking_B5_accepts_iff f g ω Lbar (x n)).2 ?_
  exact ⟨xNext, hstep, hupper⟩

omit hproblem in
/-- The first accepted B5 curvature is at least the previous trial curvature and at most
the maximum of that curvature and the product of the growth factor and `Lf`. -/
theorem B5.local_stepsize_bounds
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    [hg_proper : IsProperExtendedRealFunction g]
    [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    [hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)]
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hB5 : UsesNonEuclideanProximalGradientBacktrackingB5Rule f g ω x L s η)
    (n : ℕ) :
    let LPrev := proximal_gradient_backtracking_B2_previous_stepsize s L n
    (LPrev : ℝ) ≤ (L n : ℝ) ∧
      (L n : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (LPrev : ℝ) := by
  rcases hB5.existsIndex n with ⟨i, hi⟩
  rcases hi with ⟨hi, hLk⟩
  dsimp
  constructor
  · -- Every accepted B5 trial has the form `L_prev * η^i`, so it is at least `L_prev`.
    rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
    have hηge1 : (1 : ℝ) ≤ (η : ℝ) := le_of_lt η.2
    have hLPrev_nonneg :
        0 ≤ (proximal_gradient_backtracking_B2_previous_stepsize s L n : ℝ) := by
      exact le_of_lt (proximal_gradient_backtracking_B2_previous_stepsize s L n).2
    exact le_mul_of_one_le_right hLPrev_nonneg (one_le_pow₀ hηge1)
  · cases i with
    | zero =>
        rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
        simp
    | succ m =>
        let LPrev : PosReal := proximal_gradient_backtracking_B2_previous_stepsize s L n
        let Ltrial : PosReal := proximal_gradient_backtracking_trial_stepsize LPrev η m
        have hreject :
            ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
                f g ω Ltrial (x n) := by
          exact
            IsBacktrackingProcedureB5Index.not_accepts_of_lt
              f g ω hi (Nat.lt_succ_self m)
        have htrial_lt_lf : (Ltrial : ℝ) < (Lf : ℝ) := by
          refine lt_of_not_ge fun hnot ↦ ?_
          exact hreject <|
            B5.accepts_of_lf_le
              hproblem htraj n Ltrial hnot
        have haccepted_eq :
            (L n : ℝ) = (Ltrial : ℝ) * (η : ℝ) := by
          simp [hLk, Ltrial, LPrev, proximal_gradient_backtracking_trial_stepsize_coe,
            pow_succ, mul_assoc]
        have haccepted_lt :
            (L n : ℝ) < (η : ℝ) * (Lf : ℝ) := by
          have hη_pos : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
          rw [haccepted_eq]
          nlinarith
        exact le_trans (le_of_lt haccepted_lt) (le_max_left _ _)

/-- Multiplying the B5 rate constant by the positive smoothness bound gives the maximum of
the scaled growth factor and the seed curvature. -/
private lemma alpha_mul_lf_eq_max
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hLf : 0 < (Lf : ℝ))
    (hα : α = max (η : ℝ) ((s : ℝ) / (Lf : ℝ))) :
    max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) = α * (Lf : ℝ) := by
  rw [hα, max_mul_of_nonneg _ _ hLf.le, div_mul_cancel₀ _ hLf.ne']

/-- The constant-or-B5 sublinear-rate rule forces its rate constant `α` to be positive. -/
theorem SublinearRateRule.alpha_pos
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α) :
    0 < α := by
  rcases hrule with ⟨hα, _⟩ | ⟨_, _, η, hα, _⟩
  · simpa [hα]
  · rw [hα]
    have hη_pos : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
    exact lt_of_lt_of_le hη_pos (le_max_left _ _)

/-- The non-Euclidean sublinear-rate rule uniformly bounds each accepted curvature by `α * Lf`. -/
theorem SublinearRateRule.stepsize_le
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α)
    (n : ℕ) :
    (L n : ℝ) ≤ α * (Lf : ℝ) := by
  rcases hrule with ⟨hα, hLconst⟩ | ⟨hLf, s, η, hα, hB5⟩
  · -- In the constant branch, every curvature estimate equals `L_f`.
    simpa [hα, hLconst n]
  · have hglobal :
        (L n : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) := by
      induction n with
      | zero =>
          have hlocal :=
            B5.local_stepsize_bounds hproblem
              (hg_proper := hproblem.g_proper)
              (hg_closed := hproblem.g_lowerSemicontinuousFact)
              (hg_convex := hproblem.g_convexFact) (hω := hω)
              htraj hB5 0
          simpa [proximal_gradient_backtracking_B2_previous_stepsize_zero] using hlocal.2
      | succ n ih =>
          have hlocal :=
            B5.local_stepsize_bounds hproblem
              (hg_proper := hproblem.g_proper)
              (hg_closed := hproblem.g_lowerSemicontinuousFact)
              (hg_convex := hproblem.g_convexFact) (hω := hω)
              htraj hB5 (n + 1)
          have hstep :
              (L (n + 1) : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (L n : ℝ) := by
            simpa [proximal_gradient_backtracking_B2_previous_stepsize_succ] using hlocal.2
          have hmax_le :
              max ((η : ℝ) * (Lf : ℝ)) (L n : ℝ) ≤
                max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) := by
            exact max_le (le_max_left _ _) ih
          exact le_trans hstep hmax_le
    have hαlf :
        max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) = α * (Lf : ℝ) :=
      alpha_mul_lf_eq_max hLf hα
    simpa [hαlf] using hglobal

end NonEuclideanProximalGradient
