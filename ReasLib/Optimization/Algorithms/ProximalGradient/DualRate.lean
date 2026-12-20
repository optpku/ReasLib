/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
public import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexRate
public import ReasLib.Optimization.Duality.LinearComposite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rates for dual proximal gradient

When the Lagrange dual supremum is attained, negating the dual objective
gives a convex composite minimization problem. With an admissible
constant curvature `L`, its proximal-gradient rate gives the dual gap
bound `L ‖y₀ - y⋆‖² / (2 k)` at every positive index.

Strong convexity of the primal term bounds the squared distance from
the recovered primal argmax to a primal minimizer, with the same
inverse-linear decay.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

public section

universe u v

noncomputable section

open InnerProductSpace (toDualMap)

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

/-- A coordinate attaining the Lagrange dual supremum minimizes the sum of the Riesz-pulled-back
dual terms when `f` is proper and lower semicontinuous with strongly convex real part on its
effective domain, and `g` is proper and convex. -/
lemma optimalDualPoint_mem_unconstrainedSolutionsMinimizationView
    (σ : PosReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    {yStar : V}
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value f g A) :
    yStar ∈ unconstrained_problem_solutions
      ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) := by
  -- Rewrite the minimization surface to `-q` and use the global maximality encoded in `qOpt`.
  rw [mem_unconstrained_problem_solutions_iff_forall_le]
  intro yBar
  rw [dualCompositeObjective_eq_negDualObjective
      (f := f)
      (g := g)
      (A := A)
      σ
      hf_proper
      hf_closed
      hf_strong
      hg_proper
      hg_convex
      yStar,
    dualCompositeObjective_eq_negDualObjective
      (f := f)
      (g := g)
      (A := A)
      σ
      hf_proper
      hf_closed
      hf_strong
      hg_proper
      hg_convex
      yBar]
  have hq_le : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A :=
    dualObjective_le_dualProblemValue (f := f) (g := g) (A := A) yBar
  have hneg : -(dual_based_proximal_gradient_lagrange_dual_problem_value f g A) ≤
    -(dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar) := by
    simpa using (EReal.neg_le_neg_iff.mpr hq_le)
  simpa [hyStar] using hneg

/-- For proper lower-semicontinuous `f` whose real part is strongly convex on its effective
domain, and proper convex `g`, an attained dual supremum gives a convex composite smooth
minimization problem. Its objective is the sum of the Riesz-pulled-back dual terms, its
optimal value is the negative real dual value, and its smoothness bound is the admissible
parameter `L`. -/
lemma dualMinimizationView_isConvexCompositeSmoothMinimizationProblem
    (σ : PosReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    {yStar : V}
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value f g A) :
    IsConvexCompositeSmoothMinimizationProblem
      (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
      (unconstrained_problem_solutions
        ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))))
      (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
      (PosReal.toNNReal (L : PosReal)) := by
  let hGproper :=
    dual_based_proximal_gradient_dual_G_primal_proper
      (g := g)
      hg_proper
      hg_convex
  have hF_eq : (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) =
    fun y : V ↦ conjugate_function_primal f (A.adjoint y) := by
    funext y
    exact dual_based_proximal_gradient_dual_F_primal_apply (f := f) (A := A) y
  have hG_eq : (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) = fun y : V ↦ conjugate_function_primal g (-y) := by
    funext y
    exact dual_based_proximal_gradient_dual_G_primal_apply (g := g) y
  have hF_ne_bot :
      ∀ y : V, (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) y ≠ ⊥ := by
    intro y
    rw [hF_eq]
    exact
      (dual_based_proximal_gradient_dual_F_primal_finite_valued
        (σ := σ)
        (f := f)
        (A := A)
        hf_proper
        hf_closed
        hf_strong
        y).1
  have hF_closed : LowerSemicontinuous
    (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    -- Closedness of `f∗` survives precomposition with the adjoint.
    rw [hF_eq]
    exact
      (conjugate_function_closed_and_convex f).1.comp
        A.adjoint.toContinuousLinearMap.continuous
  have hF_convex : is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    rw [hF_eq]
    exact dual_based_proximal_gradient_dual_F_primal_convex (f := f) (A := A)
  have hG_closed : LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    rw [hG_eq]
    exact
      (dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g := g)).1
  have hG_convex : is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    rw [hG_eq]
    exact
      (dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g := g)).2
  have hF_eff_univ : effective_domain
    (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) = Set.univ := by
    rw [hF_eq]
    ext y
    constructor
    · intro _
      simp
    · intro _
      exact
        mem_effective_domain.mpr
          (dual_based_proximal_gradient_dual_F_primal_finite_valued
            (σ := σ)
            (f := f)
            (A := A)
            hf_proper
            hf_closed
            hf_strong
            y).2
  have hF_smooth_base :
      is_l_smooth_on
        (fun y : V ↦ ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) y).toReal)
        Set.univ
        (Real.toNNReal (1 / (σ : ℝ)) * ‖A.toContinuousLinearMap‖₊ ^ (2 : ℕ)) := by
    rw [hF_eq]
    exact
      dual_based_proximal_gradient_dual_F_primal_is_l_smooth
        (σ := σ)
        (f := f)
        (A := A)
        hf_proper
        hf_closed
        hf_strong
  have hconst_le :
      (Real.toNNReal (1 / (σ : ℝ)) * ‖A.toContinuousLinearMap‖₊ ^ (2 : ℕ) : NNReal) ≤
        PosReal.toNNReal (L : PosReal) := by
    apply NNReal.coe_le_coe.mpr
    calc
      (((Real.toNNReal (1 / (σ : ℝ)) * ‖A.toContinuousLinearMap‖₊ ^ (2 : ℕ) : NNReal) : ℝ))
          =
            (‖A.toContinuousLinearMap‖ ^ (2 : ℕ)) / (σ : ℝ) := by
              have hσ_nonneg : 0 ≤ 1 / (σ : ℝ) := le_of_lt (one_div_pos.mpr σ.2)
              rw [NNReal.coe_mul, NNReal.coe_pow, Real.toNNReal_of_nonneg hσ_nonneg]
              simp
              ring
      _ =
            dual_based_proximal_gradient_dual_lipschitz_constant
              A.toContinuousLinearMap σ := by
              rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq]
      _ ≤ (L : ℝ) :=
            DualBasedProximalGradientDualStepsizeParameter.lower_bound L
      _ = (((PosReal.toNNReal (L : PosReal) : NNReal) : ℝ)) := by
            simp [PosReal.coe_toNNReal]
  have hF_smooth :
      is_l_smooth_on
        (fun y : V ↦ ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) y).toReal)
        Set.univ
        (PosReal.toNNReal (L : PosReal)) := by
    exact is_l_smooth_on.mono hF_smooth_base hconst_le
  have hqOpt_ne_top : dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊤ := by
    rw [← hyStar]
    exact
      dualObjective_ne_top
        (f := f)
        (g := g)
        (A := A)
        σ
        hf_proper
        hf_closed
        hf_strong
        hg_proper
        hg_convex
        yStar
  have hqOpt_ne_bot : dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊥ := by
    rcases
        exists_dualObjective_ne_bot
          (f := f)
          (g := g)
          (A := A)
          σ
          hf_proper
          hf_closed
          hf_strong
          hg_proper
          hg_convex with
      ⟨y0, hy0⟩
    have hy0_le : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y0 ≤
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A :=
      dualObjective_le_dualProblemValue (f := f) (g := g) (A := A) y0
    intro hqOpt_bot
    rw [hqOpt_bot] at hy0_le
    have hy0_bot : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y0 ≤ ⊥ := hy0_le
    exact hy0 (le_bot_iff.mp hy0_bot)
  have hneg_qOpt_coe :
      (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) =
        -(dual_based_proximal_gradient_lagrange_dual_problem_value f g A) := by
    -- Coerce the finite optimal value to `ℝ`, then negate the equality.
    simpa using congrArg Neg.neg (EReal.coe_toReal hqOpt_ne_top hqOpt_ne_bot)
  refine
    { f_ne_bot := hF_ne_bot
      g_proper := by
        rw [hG_eq]
        exact hGproper
      f_closed := hF_closed
      g_closed := hG_closed
      f_convex := hF_convex
      g_convex := hG_convex
      g_effective_domain_subset_interior_f_effective_domain := ?_
      f_toReal_smooth_on_interior_effective_domain := ?_
      optimal_set_eq := rfl
      optimal_set_nonempty := ?_
      optimal_value_isGLB := ?_ }
  · intro y hy
    -- The smooth term is finite everywhere, so its interior effective domain is `Set.univ`.
    rw [hF_eff_univ]
    simp
  · -- Promote the canonical smoothness constant to the actual stepsize parameter `L`.
    rw [hF_eff_univ]
    simpa using hF_smooth
  · refine ⟨yStar, ?_⟩
    exact
      optimalDualPoint_mem_unconstrainedSolutionsMinimizationView
        (f := f)
        (g := g)
        (A := A)
        σ
        hf_proper
        hf_closed
        hf_strong
        hg_proper
        hg_convex
        hyStar
  · constructor
    · rintro _ ⟨yBar, rfl⟩
      -- Lower bounds on `-q` come from upper bounds on `q`.
      calc
        (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) =
          -(dual_based_proximal_gradient_lagrange_dual_problem_value f g A) := hneg_qOpt_coe
        _ ≤ -(dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar) := by
              simpa using
                (EReal.neg_le_neg_iff.mpr
                  (dualObjective_le_dualProblemValue (f := f) (g := g) (A := A) yBar))
        _ = ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) yBar := by
              rw [dualCompositeObjective_eq_negDualObjective
                (f := f)
                (g := g)
                (A := A)
                σ
                hf_proper
                hf_closed
                hf_strong
                hg_proper
                hg_convex
                yBar]
    · intro b hb
      have hyStar_lb : b ≤ ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) yStar := hb ⟨yStar, rfl⟩
      -- Evaluating the lower bound at an optimal point recovers exactly `-qOpt`.
      calc
        b ≤ ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) yStar := hyStar_lb
        _ = -(dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar) := by
              rw [dualCompositeObjective_eq_negDualObjective
                (f := f)
                (g := g)
                (A := A)
                σ
                hf_proper
                hf_closed
                hf_strong
                hg_proper
                hg_convex
                yStar]
        _ = -(dual_based_proximal_gradient_lagrange_dual_problem_value f g A) := by rw [hyStar]
        _ = (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) := hneg_qOpt_coe.symm

/-- For proper lower-semicontinuous `f` whose real part is strongly convex on its effective
domain, and proper convex `g`, an initialized dual proximal-gradient trajectory with
admissible constant parameter `L` has dual gap at most `L ‖y0 - yStar‖ ^ 2 / (2 * k)` at each
positive index `k`, where `yStar` attains the supremum of `q(y) = -f*(Aᵀ y) - g*(-y)`. -/
theorem dual_based_proximal_gradient_dual_objective_gap_le
    (σ : PosReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (y : ℕ → V) (y0 yStar : V)
    (htraj : is_dual_based_proximal_gradient_dual_trajectory
      (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) L y y0)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
        dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) ≤
      (((L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) : ℝ) : EReal) := by
  let hproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions
          ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
            (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)) :=
    dualMinimizationView_isConvexCompositeSmoothMinimizationProblem
      (f := f)
      (g := g)
      (A := A)
      σ
      hf_proper
      hf_closed
      hf_strong
      hg_proper
      hg_convex
      L
      hyStar
  have htrajPG :
      is_proximal_gradient_trajectory
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) y (fun _ ↦ (L : PosReal)) :=
    htraj.toIsProximalGradientTrajectory
  have hyStarMin :
      yStar ∈ unconstrained_problem_solutions
        ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :=
    optimalDualPoint_mem_unconstrainedSolutionsMinimizationView
      (f := f)
      (g := g)
      (A := A)
      σ
      hf_proper
      hf_closed
      hf_strong
      hg_proper
      hg_convex
      hyStar
  have hrule :
      hproblem.SourceSublinearRateStepsizeRule y (fun _ ↦ (L : PosReal)) htrajPG 1 := by
    -- Use the constant-step rule with smoothness bound `L`.
    exact Or.inl ⟨rfl, fun _ ↦ rfl⟩
  have hqOpt_ne_top : dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊤ := by
    rw [← hyStar]
    exact
      dualObjective_ne_top
        (f := f)
        (g := g)
        (A := A)
        σ
        hf_proper
        hf_closed
        hf_strong
        hg_proper
        hg_convex
        yStar
  have hqOpt_ne_bot : dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊥ := by
    rcases
        exists_dualObjective_ne_bot
          (f := f)
          (g := g)
          (A := A)
          σ
          hf_proper
          hf_closed
          hf_strong
          hg_proper
          hg_convex with
      ⟨yBar, hyBar⟩
    have hyBar_le : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A :=
      dualObjective_le_dualProblemValue (f := f) (g := g) (A := A) yBar
    intro hqOpt_bot
    rw [hqOpt_bot] at hyBar_le
    have hyBar_bot : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤ ⊥ := hyBar_le
    exact hyBar (le_bot_iff.mp hyBar_bot)
  have hneg_qOpt_coe :
      (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) =
        -(dual_based_proximal_gradient_lagrange_dual_problem_value f g A) := by
    -- Coerce the finite optimal value to `ℝ`, then negate on both sides.
    simpa using congrArg Neg.neg (EReal.coe_toReal hqOpt_ne_top hqOpt_ne_bot)
  have hrate :
      ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) (y k) -
        (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) ≤
        (((1 * ((PosReal.toNNReal (L : PosReal) : NNReal) : ℝ) * ‖y 0 - yStar‖ ^ (2 : ℕ) /
            (2 * (k : ℝ)) : ℝ)) : EReal) := by
    -- Apply the composite minimization objective-gap estimate.
    simpa using
      proximal_gradient_convex_objective_gap_le
        (hproblem := hproblem)
        (htraj := htrajPG)
        (hrule := hrule)
        (hxStar := hyStarMin)
        k
        hk
  -- Convert the minimization gap to the dual maximization gap.
  have hleft :
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) =
        ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) (y k) -
          (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) := by
    rw [dualCompositeObjective_eq_negDualObjective
        (f := f)
        (g := g)
        (A := A)
        σ
        hf_proper
        hf_closed
        hf_strong
        hg_proper
        hg_convex
        (y k),
      hneg_qOpt_coe]
    simp [sub_eq_add_neg, add_comm]
  rw [hleft]
  simpa [htraj.zero_eq, PosReal.coe_toNNReal, one_mul] using hrate

/-- Along a dual proximal-gradient trajectory with admissible parameter L, primal argmax points
have squared distance to a primal minimizer at most L ‖y0 - yStar‖² / (σ k) for k ≥ 1,
where yStar attains the dual supremum. -/
theorem dual_proximal_gradient_primal_sequence_sqdist_le_of_dual_trajectory
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (x : ℕ → E) (y : ℕ → V)
    (htraj : is_dual_based_proximal_gradient_dual_trajectory
      (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) L y y0)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax f A (y k))
    (xStar : E)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((σ : ℝ) * (k : ℝ)) := by
  have hhalf_gap :
      ((((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) := by
    simpa using
      half_sigma_sqdist_le_dual_gap_of_primal_argmax
        (f := f)
        (g := g)
        (A := A)
        σ
        h_problem
        (y k)
        (x k)
        xStar
        (hx k)
        hxStar
  have hgap_rate :
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) ≤
      (((L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) : ℝ) : EReal) := by
    simpa using
      dual_based_proximal_gradient_dual_objective_gap_le
        (f := f)
        (g := g)
        (A := A)
        σ
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
        h_problem.g_proper
        h_problem.g_convex
        L
        y
        y0
        yStar
        htraj
        hyStar
        k
        hk
  have hbound_ereal :
      ((((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (((L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) : ℝ) : EReal) :=
    le_trans hhalf_gap hgap_rate
  have hbound_real :
      ((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) ≤
        (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) := by
    exact EReal.coe_le_coe_iff.mp hbound_ereal
  have hσ_pos : 0 < (σ : ℝ) := σ.2
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by
    linarith
  have hden_pos : 0 < 2 * (k : ℝ) := by
    positivity
  have hmul :
      (((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ)) * (2 * (k : ℝ)) ≤
        (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    exact (le_div_iff₀ hden_pos).mp hbound_real
  have hscaled :
      (σ : ℝ) * ‖x k - xStar‖ ^ (2 : ℕ) * (k : ℝ) ≤
        (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    nlinarith
  have htotal_pos : 0 < (σ : ℝ) * (k : ℝ) :=
    mul_pos hσ_pos hk_pos
  exact
    (le_div_iff₀ htotal_pos).2 <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled

/-- For a primal-representation dual proximal-gradient trajectory with admissible constant
parameter L, the squared distance to a primal minimizer is at most L ‖y0 - yStar‖² / (σ k)
for k ≥ 1, where yStar attains the dual supremum. -/
theorem dual_proximal_gradient_primal_sequence_sqdist_le
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (x : ℕ → E) (y : ℕ → V)
    (htraj : is_dual_proximal_gradient_primal_trajectory f g A L y0 x y)
    (xStar : E)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((σ : ℝ) * (k : ℝ)) := by
  simpa using
    dual_proximal_gradient_primal_sequence_sqdist_le_of_dual_trajectory
      f
      g
      A
      σ
      L
      h_problem
      y0
      x
      y
      (is_dual_proximal_gradient_primal_trajectory.toDualTrajectory
        (f := f)
        (g := g)
        (A := A)
        h_problem
        htraj)
      (fun k ↦ htraj.primal_step k)
      xStar
      hxStar
      yStar
      hyStar
      k
      hk

end
