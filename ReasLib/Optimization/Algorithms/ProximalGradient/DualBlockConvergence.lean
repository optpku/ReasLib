/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.DualBlockProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.BlockConvergence
import ReasLib.Optimization.Duality.LinearComposite
public import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rates for randomized dual block proximal gradient

The randomized dual iteration agrees pathwise with block proximal
gradient applied to the negated dual objective. For independent,
uniformly sampled blocks, this representation yields a sublinear
expected dual gap. Strong convexity bounds the squared distance of a
recovered primal point to a primal minimizer by `2 / σ` times the
dual gap, giving a corresponding bound in expectation.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

public section

noncomputable section

universe u v

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal Gradient RealInnerProductSpace

section

variable {Ω : Type v} {E : Type u} {p : ℕ}
variable [NeZero p]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
variable (y0 : Fin p → E)
variable (sampled_block : ℕ → Ω → Fin p)
variable (x : ℕ → Ω → E)
variable (y : ℕ → Ω → Fin p → E)

variable
  (h_problem : IsDualBlockProximalGradientProblem f g σ)
  (h_traj :
    ∀ ω,
      is_dual_block_proximal_gradient_primal_trajectory
        f g σ (fun n ↦ sampled_block n ω) y0
        (fun n ↦ x n ω)
        (fun n ↦ y n ω))
  (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
  (h_sampled_block_indep : iIndepFun sampled_block μ)
  (h_sampled_block_uniform :
    ∀ k (i : Fin p), μ ((sampled_block k) ⁻¹' {i}) = 1 / (p : ℝ≥0∞))
  (yStar : Fin p → E)
  (hyStar : yStar ∈ Λ*(f, g))
  (hy0_finite : y0 ∈ finite_domain (q(f, g)))
  (hyStar_finite : yStar ∈ finite_domain (q(f, g)))

/-- For a dual block problem with a finite initial dual point and a finite dual optimizer,
the minimization view satisfies the randomized block proximal-gradient assumptions
with constant block weight σ⁻¹. -/
lemma dual_block_minimization_view_randomized_assumptions
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (hyStar : yStar ∈ Λ*(f, g))
    (hy0_finite : y0 ∈ finite_domain (q(f, g)))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g))) :
    RandomizedBlockProximalGradientAssumptions
      (DualBlockMinimizationView.smoothTerm f)
      (fun i z ↦ conjugate_function_primal (g i) (-z))
      (fun _ : Fin p ↦ fun w : Fin p → E ↦
        (∇ fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j))
      (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
      (-EReal.toReal (q_opt(f, g)))
      (fun _ : Fin p ↦ σ⁻¹) := by
  let sumLinearMap : (Fin p → E) →ₗ[ℝ] E :=
    { toFun := fun w ↦ ∑ j : Fin p, w j
      map_add' := by
        intro w z
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro a w
        simp [Finset.smul_sum] }
  let sumCLM : (Fin p → E) →L[ℝ] E :=
    { toLinearMap := sumLinearMap
      cont := sumLinearMap.continuous_of_finiteDimensional }
  have hsmooth_domain_univ :
      effective_domain (DualBlockMinimizationView.smoothTerm (p := p) f) = Set.univ := by
    ext w
    constructor
    · intro _
      simp
    · intro _
      rw [mem_effective_domain, DualBlockMinimizationView.smoothTerm_apply]
      simpa using
        (dual_based_proximal_gradient_dual_F_primal_finite_valued
          (σ := σ)
          (f := f)
          (A := (LinearMap.id : E →ₗ[ℝ] E))
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex
          (∑ j : Fin p, w j)).2
  have hsmooth_convex :
      is_convex_function (DualBlockMinimizationView.smoothTerm (p := p) f) := by
    -- Pull convexity of `f∗` back along the block-sum linear map.
    simpa [sumLinearMap, DualBlockMinimizationView.smoothTerm_apply] using
      is_convex_function_precompose_linearMap_add
        (f := (conjugate_function_primal f))
        (conjugate_function_closed_and_convex f).2
        sumLinearMap
        0
  have hsmooth_precompose :
      is_l_smooth_on
        (fun w : Fin p → E ↦ (conjugate_function_primal f (sumCLM w)).toReal)
        Set.univ
        (Real.toNNReal (1 / (σ : ℝ)) * ‖sumCLM‖₊ ^ (2 : ℕ)) := by
    -- Global smoothness of `z ↦ (conjugate_function_primal f z).toReal` is stable under linear precomposition.
    simpa using
      (is_l_smooth_on.precompose_continuousAffineMap
        (φ := sumCLM.toContinuousAffineMap)
        (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
          σ f
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex))
  have hsmooth_diff_univ :
      DifferentiableOn
        ℝ
        (fun w : Fin p → E ↦ (DualBlockMinimizationView.smoothTerm (p := p) f w).toReal)
        Set.univ := by
    have hsmooth_toReal_eq :
        (fun w : Fin p → E ↦ (conjugate_function_primal f (sumCLM w)).toReal) =
          fun w : Fin p → E ↦ (DualBlockMinimizationView.smoothTerm (p := p) f w).toReal := by
      funext w
      simp [sumCLM, sumLinearMap, DualBlockMinimizationView.smoothTerm_apply]
    intro w hw
    -- Differentiate the precomposed smooth conjugate on the whole block space.
    rw [← hsmooth_toReal_eq]
    exact (hsmooth_precompose.1 w (by simp)).differentiableWithinAt
  have hsmooth_closed :
      LowerSemicontinuous (DualBlockMinimizationView.smoothTerm (p := p) f) := by
    -- Lower semicontinuity of `f∗` is stable under continuous precomposition.
    have hclosed :
        LowerSemicontinuous (fun w : Fin p → E ↦ (conjugate_function_primal f) (sumCLM w)) :=
      (conjugate_function_closed_and_convex f).1.comp sumCLM.continuous
    simpa [sumCLM, DualBlockMinimizationView.smoothTerm_apply] using! hclosed
  have hyStar_minimization :
      yStar ∈ unconstrained_problem_solutions (DualBlockMinimizationView.objective f g) := by
    -- The source dual optimizer is exactly a minimizer of the minimization view.
    exact
      optimal_dual_point_mem_unconstrained_problem_solutions_minimization_view
        (σ := σ)
        (f := f)
        (g := g)
        h_problem
        hyStar
  refine
    RandomizedBlockProximalGradientAssumptions.ofIsBlockProximalGradientProblem ?_ hsmooth_convex ?_
  · refine
      { f_ne_bot := ?_
        block_g_proper := ?_
        block_g_closed := ?_
        block_g_convex := ?_
        f_closed := hsmooth_closed
        g_effective_domain_subset_interior_f_effective_domain := ?_
        optimal_set_eq := rfl
        optimal_set_nonempty := ⟨yStar, hyStar_minimization⟩
        optimal_value_isGLB :=
          dual_block_minimization_view_optimal_value_isGLB
            (σ := σ)
            (f := f)
            (g := g)
            (y0 := y0)
            (yStar := yStar)
            h_problem
            hyStar
            hy0_finite
            hyStar_finite
        block_partial_gradient_spec := ?_
        block_partial_gradient_lipschitz := ?_ }
    · intro w
      -- Properness of `f` prevents the smooth conjugate term from taking the value `⊥`.
      simpa [DualBlockMinimizationView.smoothTerm_apply, conjugate_function_primal_apply] using
        conjugate_function_ne_bot_of_proper
          f
          h_problem.toIsProperExtendedRealFunction
          (InnerProductSpace.toDualMap ℝ E (∑ j : Fin p, w j))
    · intro i
      -- Each block penalty is a proper conjugate composed with negation.
      exact
        dual_based_proximal_gradient_dual_G_primal_proper
          (g i)
          (h_problem.g_proper i)
          (h_problem.g_convex i)
    · intro i
      -- The block conjugate composed with negation is lower semicontinuous.
      exact
        (dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g i)).1
    · intro i
      -- The block conjugate composed with negation is convex.
      exact
        (dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g i)).2
    · intro w hw
      -- The smooth minimization-view term is finite everywhere, so its interior effective domain
      -- is all of block space.
      simpa [hsmooth_domain_univ]
    · intro i w hw
      -- The block-slice derivative is the conjugate gradient at the aggregated block sum.
      exact
        dual_block_minimization_view_block_partial_gradient_spec
          (σ := σ)
          (f := f)
          (g := g)
          h_problem
          i
          w
    · intro i w d hw hwd
      -- The global `1 / σ` smoothness of the conjugate gives the blockwise Lipschitz bound.
      exact
        dual_block_minimization_view_block_partial_gradient_lipschitz
          (σ := σ)
          (f := f)
          (g := g)
          h_problem
          i
          w
          d
  · -- Route correction: after identifying the smooth-term effective domain with `Set.univ`, the
    -- differentiability field is just the global differentiability of the precomposed conjugate.
    simpa [hsmooth_domain_univ] using hsmooth_diff_univ

/-- Every realized successor dual iterate has finite objective value when the initial dual
point has finite objective value. -/
lemma randomized_dbpg_dual_iterate_mem_finite_domain
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (hy0_finite : y0 ∈ finite_domain (q(f, g)))
    (k : ℕ) :
    ∀ ω, y (k + 1) ω ∈ finite_domain (q(f, g)) := by
  have hy_all : ∀ n : ℕ, ∀ ω, y n ω ∈ finite_domain (q(f, g)) := by
    intro n
    induction n with
    | zero =>
        intro ω
        -- The realized DBPG trajectory starts from the prescribed finite initial dual point.
        simpa [is_dual_block_proximal_gradient_primal_trajectory_zero (h_traj ω)] using hy0_finite
    | succ n ihn =>
        intro ω
        -- One primal-representation DBPG step preserves finiteness of the source dual value.
        exact
          dual_block_primal_y_step_mem_finite_domain
            (σ := σ)
            (f := f)
            (g := g)
            h_problem
            (ihn ω)
            (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) n).2
  -- Specialize the global iterate invariant to the sampled time `k + 1`.
  intro ω
  exact hy_all (k + 1) ω

/-- Along every sample path, the realized dual iterates agree with the randomized block
proximal-gradient iterates of the minimization view for the same sampled block choices. -/
lemma randomized_dbpg_realized_minimization_view_method_eq
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          (∇ fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹))
    (hy0_eff :
      y0 ∈ effective_domain (DualBlockMinimizationView.regularizer g)) :
    ∀ ω n,
      y n ω =
        randomized_block_proximal_gradient_method
          hRBPG.toIsBlockProximalGradientProblem
          (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
          (fun m ↦ sampled_block m ω)
          n := by
  intro ω n
  induction n with
  | zero =>
      -- The realized DBPG path and the RBPG path start from the same initial point.
      simpa [randomized_block_proximal_gradient_method_zero,
        is_dual_block_proximal_gradient_primal_trajectory_zero (h_traj ω)] using
        (hRBPG.toIsBlockProximalGradientProblem.interior_effective_domain_point_coe
          ⟨y0, hy0_eff⟩).symm
  | succ n ihn =>
      let hcore := hRBPG.toIsBlockProximalGradientProblem
      let yRBPG :=
        randomized_block_proximal_gradient_method
          hcore
          (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
          (fun m ↦ sampled_block m ω)
          n
      have hσ0 : (σ : ℝ) ≠ 0 := ne_of_gt σ.2
      have hσ : (1 / (σ⁻¹ : PosReal) : ℝ) = (σ : ℝ) := by
        change (1 : ℝ) / ((σ : ℝ)⁻¹) = (σ : ℝ)
        field_simp [hσ0]
      have hstep :
          y (n + 1) ω ∈
            dual_block_proximal_gradient_dual_step
              (fun i z ↦ conjugate_function_primal (g i) (-z))
              (∇ fun z : E ↦ (conjugate_function_primal f z).toReal)
              σ
              (sampled_block n ω)
              yRBPG := by
        have hx_argmax :
            x n ω ∈ dual_proximal_gradient_primal_x_argmax
              f
              LinearMap.id
              (∑ j : Fin p, y n ω j) := by
          exact (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) n).1
        have hx_eq :
            x n ω = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, y n ω j) := by
          exact
            dual_primal_argmax_eq_conjugate_gradient
              (f := f)
              (g := g)
              (σ := σ)
              h_problem
              hx_argmax
        have hprimal_step :
            y (n + 1) ω ∈
              dual_block_proximal_gradient_primal_y_step
                g
                σ
                ((∇ fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, y n ω j))
                (y n ω)
                (sampled_block n ω) := by
          simpa [hx_eq] using (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) n).2
        -- Rewrite the realized block step at the corresponding minimization-view iterate.
        simpa [yRBPG, ihn] using
          (dual_block_proximal_gradient_dual_step_iff_mem_dual_block_proximal_gradient_primal_y_step
            (f := f)
            (g := g)
            (σ := σ)
            h_problem.toIsProperExtendedRealFunction
            h_problem.f_closed
            h_problem.f_strongly_convex
            h_problem.g_proper
            h_problem.g_closed
            h_problem.g_convex
            (sampled_block n ω)
            (y (n + 1) ω)
            (y n ω)).2 hprimal_step
      rw [randomized_block_proximal_gradient_method_succ]
      rw [mem_dual_block_proximal_gradient_dual_step_iff] at hstep
      rcases hstep with ⟨hactive, hrest⟩
      have hprox :
          prox[(((σ : ℝ) : EReal) • (fun z : E ↦ conjugate_function_primal (g (sampled_block n ω)) (-z)))]
              (yRBPG (sampled_block n ω) -
                (σ : ℝ) •
                  ((∇ fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, yRBPG j))) =
            {hcore.prox_point (σ⁻¹) (sampled_block n ω) yRBPG} := by
        -- The owner-level prox point is the unique active-block proximal point of the
        -- minimization-view problem.
        simpa [IsBlockProximalGradientProblem.prox_point, hσ] using
          block_partial_prox_grad_point_eq_singleton
            (fun i z ↦ conjugate_function_primal (g i) (-z))
            (fun _ : Fin p ↦ fun w : Fin p → E ↦
              (∇ fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j))
            hcore.block_g_proper
            hcore.block_g_closed
            hcore.block_g_convex
            (σ⁻¹)
            (sampled_block n ω)
            yRBPG
      have hactive_eq :
          y (n + 1) ω (sampled_block n ω) =
            hcore.prox_point (σ⁻¹) (sampled_block n ω) yRBPG := by
        -- The active block belongs to a singleton proximal set, so its value is the owner-level
        -- prox point.
        rw [hprox] at hactive
        simpa using hactive
      -- Compare the updated block and all untouched blocks separately.
      ext j
      by_cases hj : j = sampled_block n ω
      · subst hj
        simpa [yRBPG, block_coordinate_update] using hactive_eq
      · simpa [yRBPG, block_coordinate_update_apply_ne, hj] using hrest j hj

/-- For measurable, independent, uniformly distributed block samples, the real dual objective
at each realized successor is integrable under the block problem and trajectory assumptions,
with a finite initial dual point and a finite dual optimizer. -/
lemma randomized_dbpg_dual_value_integrable
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ)
    (h_sampled_block_uniform :
      ∀ k (i : Fin p), μ ((sampled_block k) ⁻¹' {i}) = 1 / (p : ℝ≥0∞))
    (hyStar : yStar ∈ Λ*(f, g))
    (hy0_finite : y0 ∈ finite_domain (q(f, g)))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (k : ℕ) :
    Integrable (fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal) μ := by
  let Hsmooth : (Fin p → E) → EReal := DualBlockMinimizationView.smoothTerm f
  let G : Fin p → E → EReal := fun i z ↦ conjugate_function_primal (g i) (-z)
  let Hdual : (Fin p → E) → EReal := DualBlockMinimizationView.objective f g
  have hRBPG :=
    dual_block_minimization_view_randomized_assumptions
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (yStar := yStar)
      h_problem
      hyStar
      hy0_finite
      hyStar_finite
  have hy0_eff :
      y0 ∈ effective_domain (separableSum G) :=
    initial_dual_point_mem_effective_domain_minimization_view
      f
      g
      y0
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hy0_finite
  have hpath :
      ∀ ω n,
        y n ω =
          randomized_block_proximal_gradient_method
            hRBPG.toIsBlockProximalGradientProblem
            (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
            (fun m ↦ sampled_block m ω)
            n :=
    randomized_dbpg_realized_minimization_view_method_eq
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (sampled_block := sampled_block)
      (x := x)
      (y := y)
      h_problem
      h_traj
      hRBPG
      hy0_eff
  have hobjective_integrable :
      Integrable
        (fun ω ↦
          (Hdual
            (randomized_block_proximal_gradient_method
              hRBPG.toIsBlockProximalGradientProblem
              (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
              (fun m ↦ sampled_block m ω)
              (k + 1))).toReal)
        μ := by
    let history : Ω → Fin k → Fin p :=
      fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) k
    let joint : Ω → (Fin k → Fin p) × Fin p :=
      fun ω ↦ (history ω, sampled_block k ω)
    let ψ : (Fin k → Fin p) → Fin p → ℝ :=
      fun ξ i ↦
        (Hdual
          (randomized_block_proximal_gradient_method
            hRBPG.toIsBlockProximalGradientProblem
            (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
            (rbpgHistoryWithCurrent k ξ i)
            (k + 1))).toReal
    let φ : ((Fin k → Fin p) × Fin p) → ℝ := fun z ↦ ψ z.1 z.2
    have hhistory_meas : Measurable history := by
      -- The frozen history is measurable because each coordinate is one sampled block.
      refine measurable_pi_iff.2 fun t ↦ ?_
      simpa [history, randomized_block_history] using h_sampled_block_meas t
    have hjoint_meas : Measurable joint := by
      -- Pairing the frozen history with the current block preserves measurability.
      exact hhistory_meas.prodMk (h_sampled_block_meas k)
    have hrepr :
        (fun ω ↦
          (Hdual
            (randomized_block_proximal_gradient_method
              hRBPG.toIsBlockProximalGradientProblem
              (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
              (fun m ↦ sampled_block m ω)
              (k + 1))).toReal) =
          fun ω ↦ ψ (history ω) (sampled_block k ω) := by
      -- Rewrite the `(k + 1)`-st iterate through the frozen-history/current-block decomposition.
      funext ω
      have hω :=
        rbpgPathwiseIterate_succ_eq_historyCurrent
          hRBPG
          ⟨y0, hy0_eff⟩
          sampled_block
          ω
          k
      simpa [rbpg_pathwise_iterate, history, ψ] using
        congrArg (fun z ↦ (Hdual z).toReal) hω
    have hφ_int : Integrable φ (μ.map joint) := by
      -- Any real observable of the finite joint state `(ξ₀, …, ξ_{k-1}, i_k)` is integrable.
      exact Integrable.of_finite
    have hjoint_int :
        Integrable (fun ω ↦ ψ (history ω) (sampled_block k ω)) μ := by
      simpa [joint, φ] using! hφ_int.comp_measurable hjoint_meas
    rw [hrepr]
    exact hjoint_int
  have hneg_integrable :
      Integrable (fun ω ↦ - (q(f, g) (y (k + 1) ω)).toReal) μ := by
    -- Rewrite the observable back to the source dual objective `q` pointwise.
    refine hobjective_integrable.congr ?_
    refine Filter.Eventually.of_forall ?_
    intro ω
    have hpathω := hpath ω (k + 1)
    calc
      (Hdual
          (randomized_block_proximal_gradient_method
            hRBPG.toIsBlockProximalGradientProblem
            (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
            (fun m ↦ sampled_block m ω)
            (k + 1))).toReal
          = (Hdual (y (k + 1) ω)).toReal := by
              simpa [hpathω]
      _ = (- q(f, g) (y (k + 1) ω)).toReal := by
            simpa [Hdual] using
              congrArg EReal.toReal
                (dual_block_dual_minimization_view_apply
                  f
                  g
                  h_problem.toIsProperExtendedRealFunction
                  h_problem.g_proper
                  (y (k + 1) ω))
      _ = - (q(f, g) (y (k + 1) ω)).toReal := by
            simp
  -- Negating the observable one more time recovers the desired integrability.
  simpa using hneg_integrable.neg

/-- Each realized update belongs to the canonical dual step for the block chosen at that iteration. -/
lemma realized_dbpg_dual_step_mem_canonical_dual_step
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (k : ℕ) (ω : Ω) :
    y (k + 1) ω ∈
      dual_block_proximal_gradient_dual_step
        (fun j z ↦ conjugate_function_primal (g j) (-z))
        (∇ fun z : E ↦ (conjugate_function_primal f z).toReal)
        σ
        (sampled_block k ω)
        (y k ω) := by
  have hx_argmax :
      x k ω ∈ dual_proximal_gradient_primal_x_argmax
        f
        LinearMap.id
        (∑ j : Fin p, y k ω j) := by
    -- Extract the source argmax clause from the realized trajectory owner.
    exact (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) k).1
  have hx_eq :
      x k ω = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, y k ω j) := by
    -- Route correction: normalize the source argmax witness before transporting the step owner.
    exact
      dual_primal_argmax_eq_conjugate_gradient
        (f := f)
        (g := g)
        (σ := σ)
        h_problem
        hx_argmax
  have hprimal_step :
      y (k + 1) ω ∈
        dual_block_proximal_gradient_primal_y_step
          g
          σ
          ((∇ fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, y k ω j))
          (y k ω)
          (sampled_block k ω) := by
    -- Rewrite the realized primal-representation step using the canonical gradient point.
    simpa [hx_eq] using (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) k).2
  -- Convert the primal-representation update to the canonical dual step.
  exact
    (dual_block_proximal_gradient_dual_step_iff_mem_dual_block_proximal_gradient_primal_y_step
      (f := f)
      (g := g)
      (σ := σ)
      h_problem.toIsProperExtendedRealFunction
      h_problem.f_closed
      h_problem.f_strongly_convex
      h_problem.g_proper
      h_problem.g_closed
      h_problem.g_convex
      (sampled_block k ω)
      (y (k + 1) ω)
      (y k ω)).2 hprimal_step

/-- At a realized successor with finite dual value, the squared distance to a primal minimizer
is bounded by 2 / σ times the real dual gap to the finite dual optimum. -/
lemma dbpg_pointwise_primal_sqdist_le_dual_gap_at_succ
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (xStar : E)
    (hxStar : IsMinOn (f + finite_sum_objective g) Set.univ xStar)
    (k : ℕ)
    (ω : Ω)
    (hy_finite : y (k + 1) ω ∈ finite_domain (q(f, g))) :
    ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) ≤
      (2 / (σ : ℝ)) *
        (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal) := by
  have h_problem_dup :
      IsDualBasedProximalGradientProblem
        f
        (PiLp.separableSum g)
        (dual_block_duplication E p).toLinearMap
        σ :=
    dual_block_problem_to_dual_based_problem
      (σ := σ)
      (f := f)
      (g := g)
      h_problem
  have hx_argmax_sum :
      x (k + 1) ω ∈ dual_proximal_gradient_primal_x_argmax
        f
        LinearMap.id
        (∑ j : Fin p, y (k + 1) ω j) :=
    (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) (k + 1)).1
  have hx_argmax_dup :
      x (k + 1) ω ∈
        dual_proximal_gradient_primal_x_argmax
          f
          (dual_block_duplication E p).toLinearMap
          (WithLp.toLp 2 (y (k + 1) ω)) := by
    -- Transport the realized argmax condition to the duplicated L² model.
    exact
      (mem_dual_primal_x_argmax_duplication_iff
        (f := f)
        (n := p)
        (x := x (k + 1) ω)
        (v := y (k + 1) ω)).2 hx_argmax_sum
  have hregularizer :
      PiLp.separableSum g ∘ (dual_block_duplication E p).toLinearMap =
        finite_sum_objective g := by
    funext z
    simp [Function.comp_apply, PiLp.separableSum_apply, dual_block_duplication_apply,
      finite_sum_objective_apply]
  have hdup_gap :
      ((((σ : ℝ) / 2) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        dual_based_proximal_gradient_lagrange_dual_problem_value
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p) -
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (WithLp.toLp 2 (y (k + 1) ω)) := by
    -- Apply the primal-distance estimate on the duplicated block-space model.
    exact
      half_sigma_sqdist_le_dual_gap_of_primal_argmax
        (σ := σ)
        (f := f)
        (g := PiLp.separableSum g)
        (A := dual_block_duplication E p)
        h_problem_dup
        (WithLp.toLp 2 (y (k + 1) ω))
        (x (k + 1) ω)
        xStar
        hx_argmax_dup
        (by simpa only [hregularizer] using hxStar)
  have hgap_ereal :
      ((((σ : ℝ) / 2) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        q_opt(f, g) - q(f, g) (y (k + 1) ω) := by
    -- Rewrite the duplicated-model dual gap back to the block-dual gap.
    calc
      ((((σ : ℝ) / 2) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
          dual_based_proximal_gradient_lagrange_dual_problem_value
              f
              (PiLp.separableSum g)
              (dual_block_duplication E p) -
            dual_based_proximal_gradient_lagrange_dual_objective_primal
              f
              (PiLp.separableSum g)
              (dual_block_duplication E p)
              (WithLp.toLp 2 (y (k + 1) ω)) :=
        hdup_gap
      _ = q_opt(f, g) - q(f, g) (y (k + 1) ω) := by
        rw [dual_block_problem_value_eq_duplicated_dual_problem_value
          (σ := σ) (f := f) (g := g) h_problem]
        simpa [PiLp.toLp_apply] using
          congrArg
            (fun t : EReal => q_opt(f, g) - t)
            (dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective
              (f := f)
              (g := g)
              (hg_proper := h_problem.g_proper)
              (WithLp.toLp 2 (y (k + 1) ω)))
  have hqOpt_ne_top : q_opt(f, g) ≠ ⊤ := by
    -- The attained optimal value is finite above because the chosen optimal witness lies in the
    -- finite domain of `q`.
    rw [← dual_objective_eq_of_mem_optimal_set
      f g hyStar]
    exact (mem_finite_domain.mp hyStar_finite).1.ne
  have hgap_ne_top : q_opt(f, g) - q(f, g) (y (k + 1) ω) ≠ ⊤ := by
    -- Subtracting a finite-above dual value from a finite-above optimum cannot hit `⊤`.
    have hneg_ne_top : -q(f, g) (y (k + 1) ω) ≠ ⊤ := by
      simpa [EReal.neg_eq_top_iff] using (mem_finite_domain.mp hy_finite).2
    simpa [sub_eq_add_neg] using EReal.add_ne_top hqOpt_ne_top hneg_ne_top
  have hgap_real :
      ((σ : ℝ) / 2) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) ≤
        EReal.toReal (q_opt(f, g) - q(f, g) (y (k + 1) ω)) := by
    -- Push the finite `EReal` comparison down to `ℝ`.
    exact EReal.toReal_le_toReal hgap_ereal (EReal.coe_ne_bot _) hgap_ne_top
  have hgap_scalar :
      ((σ : ℝ) / 2) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) ≤
        EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal := by
    -- Replace the right-hand side by the already verified scalar dual-gap identity.
    simpa using
      (hgap_real.trans_eq
        (dual_gap_toReal_eq_of_mem_finite_domain
          (f := f)
          (g := g)
          (yBar := y (k + 1) ω)
          (yStar := yStar)
          hyStar
          hyStar_finite
          hy_finite))
  have hσ_pos : 0 < (σ : ℝ) := σ.2
  have hscaled :
      (σ : ℝ) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) ≤
        (σ : ℝ) *
          ((2 / (σ : ℝ)) *
            (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal)) := by
    calc
      (σ : ℝ) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)
          = 2 * (((σ : ℝ) / 2) * ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)) := by ring
      _ ≤
          2 *
            (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal) := by
            gcongr
      _ =
          (σ : ℝ) *
            ((2 / (σ : ℝ)) *
              (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal)) := by
            field_simp [show (σ : ℝ) ≠ 0 by exact ne_of_gt hσ_pos]
  -- Cancel the positive factor `σ` from both sides to recover the displayed squared-distance
  -- estimate.
  exact le_of_mul_le_mul_left hscaled hσ_pos

section

include sampled_block x y h_problem h_traj h_sampled_block_meas h_sampled_block_indep
  h_sampled_block_uniform hyStar hy0_finite hyStar_finite

/-- For trajectories driven by measurable, independent, uniformly sampled blocks, assume finite
dual values at the initial point, optimizer, and sampled successor, and integrability of the
successor dual value. The expected dual gap is at most the initial block L² Lyapunov quantity
times p / (p + k + 1). -/
theorem randomized_dual_block_proximal_gradient_expected_dual_gap_le
    (k : ℕ)
    (h_dual_value_finite : ∀ ω, y (k + 1) ω ∈ finite_domain (q(f, g)))
    (h_dual_value_integrable : Integrable (fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal) μ) :
    EReal.toReal (q_opt(f, g)) - μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal] ≤
      (p : ℝ) / (p + k + 1 : ℝ) *
        ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
          EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) := by
  let Hdual : (Fin p → E) → EReal := DualBlockMinimizationView.objective f g
  let G : Fin p → E → EReal := fun i z ↦ conjugate_function_primal (g i) (-z)
  have hRBPG :=
    dual_block_minimization_view_randomized_assumptions
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (yStar := yStar)
      h_problem
      hyStar
      hy0_finite
      hyStar_finite
  have hy0_eff :
      y0 ∈ effective_domain (DualBlockMinimizationView.regularizer g) :=
    initial_dual_point_mem_effective_domain_minimization_view
      f
      g
      y0
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hy0_finite
  have hyStar_minimization :
      yStar ∈ unconstrained_problem_solutions (DualBlockMinimizationView.objective f g) := by
    -- The dual optimizer is a minimizer of `Hdual = -q`.
    exact
      optimal_dual_point_mem_unconstrained_problem_solutions_minimization_view
        (σ := σ)
        (f := f)
        (g := g)
        h_problem
        hyStar
  have hpath :
      ∀ ω n,
        y n ω =
          rbpg_pathwise_iterate
            hRBPG
            ⟨y0, hy0_eff⟩
            sampled_block
            ω
            n := by
    intro ω n
    -- The realized DBPG path is exactly the RBPG path on the minimization view.
    simpa [rbpg_pathwise_iterate] using
      randomized_dbpg_realized_minimization_view_method_eq
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (sampled_block := sampled_block)
        (x := x)
        (y := y)
        h_problem
        h_traj
        hRBPG
        hy0_eff
        ω
        n
  have hobjective_integrable :
      Integrable (fun ω ↦ (Hdual (y (k + 1) ω)).toReal) μ := by
    -- Rewrite `Hdual = -q` pointwise and reuse the assumed integrability of the sampled dual
    -- value.
    refine h_dual_value_integrable.neg.congr ?_
    refine Filter.Eventually.of_forall ?_
    intro ω
    have hobj :
        Hdual (y (k + 1) ω) = -q(f, g) (y (k + 1) ω) := by
      simpa [Hdual] using
        dual_block_dual_minimization_view_apply
          f
          g
          h_problem.toIsProperExtendedRealFunction
          h_problem.g_proper
          (y (k + 1) ω)
    simpa [hobj]
  have hpointwise_gap :
      ∀ ω,
        (Hdual (y (k + 1) ω)).toReal - (-EReal.toReal (q_opt(f, g))) =
          EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal := by
    intro ω
    -- Rewrite first to the finite `EReal` dual gap, then use the scalar dual-gap identity.
    calc
      (Hdual (y (k + 1) ω)).toReal - (-EReal.toReal (q_opt(f, g))) =
          (q_opt(f, g) - q(f, g) (y (k + 1) ω)).toReal := by
            simpa [Hdual] using
              dual_block_minimization_view_gap_toReal_eq_dual_gap
                f
                g
                h_problem.toIsProperExtendedRealFunction
                h_problem.g_proper
                hyStar
                hyStar_finite
                (h_dual_value_finite ω)
      _ =
          EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal := by
            simpa using
              dual_gap_toReal_eq_of_mem_finite_domain
                (f := f)
                (g := g)
                (yBar := y (k + 1) ω)
                (yStar := yStar)
                hyStar
                hyStar_finite
                (h_dual_value_finite ω)
  have hgap_integral :
      μ[fun ω ↦ (Hdual (y (k + 1) ω)).toReal] - (-EReal.toReal (q_opt(f, g))) =
        EReal.toReal (q_opt(f, g)) -
          μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal] := by
    -- Separate the constant-shift rewrite from the pointwise dual-gap rewrite to keep the final
    -- normalization stable.
    calc
      μ[fun ω ↦ (Hdual (y (k + 1) ω)).toReal] - (-EReal.toReal (q_opt(f, g))) =
          μ[fun ω ↦ (Hdual (y (k + 1) ω)).toReal] -
            μ[fun _ : Ω ↦ -EReal.toReal (q_opt(f, g))] := by
              simpa [integral_const]
      _ =
          μ[fun ω ↦
            (Hdual (y (k + 1) ω)).toReal - (-EReal.toReal (q_opt(f, g)))] := by
              symm
              exact
                integral_sub
                  hobjective_integrable
                  (integrable_const (-EReal.toReal (q_opt(f, g))))
      _ =
          μ[fun ω ↦
            EReal.toReal (q_opt(f, g)) -
              (q(f, g) (y (k + 1) ω)).toReal] := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall hpointwise_gap
      _ =
          EReal.toReal (q_opt(f, g)) -
            μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal] := by
              symm
              rw [integral_sub (integrable_const (EReal.toReal (q_opt(f, g))))
                h_dual_value_integrable, integral_const]
              simp
  have hgap_eq :
      rbpg_expected_objective_gap
          hRBPG
          ⟨y0, hy0_eff⟩
          sampled_block
          μ
          (k + 1) =
        EReal.toReal (q_opt(f, g)) -
          μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal] := by
    rw [rbpg_expected_objective_gap_apply]
    have hpath_integral :
        μ[fun ω ↦
          (Hdual (rbpg_pathwise_iterate hRBPG ⟨y0, hy0_eff⟩ sampled_block ω (k + 1))).toReal] =
          μ[fun ω ↦ (Hdual (y (k + 1) ω)).toReal] := by
      -- Rewrite the pathwise iterate back to the realized DBPG iterate.
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro ω
      simpa [Hdual, rbpg_pathwise_iterate] using
        congrArg
          (fun z ↦ (DualBlockMinimizationView.objective f g z).toReal)
          (hpath ω (k + 1)).symm
    change μ[fun ω ↦
      (Hdual (rbpg_pathwise_iterate hRBPG ⟨y0, hy0_eff⟩ sampled_block ω (k + 1))).toReal] -
      (-EReal.toReal (q_opt(f, g))) = _
    rw [hpath_integral]
    exact hgap_integral
  have hinit_eq :
      rbpg_initial_lyapunov
          (fun _ : Fin p ↦ σ⁻¹)
          (-EReal.toReal (q_opt(f, g)))
          Hdual
          y0
          yStar =
        (1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
          EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal := by
    rw [rbpg_initial_lyapunov_def]
    have hobj0 :
        (Hdual y0).toReal = - (q(f, g) y0).toReal := by
      -- Evaluate `Hdual = -q` at the initial dual point and take real parts.
      simpa [Hdual] using
        congrArg EReal.toReal
          (dual_block_dual_minimization_view_apply
            f
            g
            h_problem.toIsProperExtendedRealFunction
            h_problem.g_proper
            y0)
    rw [hobj0]
    -- The reciprocal-weight initial norm gives the displayed block L² term.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (congrArg
        (fun t : ℝ ↦ t + (- (q(f, g) y0).toReal - -EReal.toReal (q_opt(f, g))))
        (half_weighted_sqnorm_eq_initial_lyapunov σ y0 yStar))
  have hsublinear :
      rbpg_expected_objective_gap
          hRBPG
          ⟨y0, hy0_eff⟩
          sampled_block
          μ
          (k + 1) ≤
        (p : ℝ) / (p + k + 1 : ℝ) *
          rbpg_initial_lyapunov
            (fun _ : Fin p ↦ σ⁻¹)
            (-EReal.toReal (q_opt(f, g)))
            Hdual
            y0
            yStar := by
    -- Apply the randomized block rate to the minimization view.
    simpa [Hdual, G] using
      randomized_block_proximal_gradient_expected_objective_gap_le_sublinear
        hRBPG
        ⟨y0, hy0_eff⟩
        sampled_block
        μ
        yStar
        hyStar_minimization
        h_sampled_block_meas
        h_sampled_block_indep
        (fun n i ↦ by
          simpa using h_sampled_block_uniform n i)
        k
  calc
    EReal.toReal (q_opt(f, g)) - μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal] =
        rbpg_expected_objective_gap
          hRBPG
          ⟨y0, hy0_eff⟩
          sampled_block
          μ
          (k + 1) := hgap_eq.symm
    _ ≤
        (p : ℝ) / (p + k + 1 : ℝ) *
          rbpg_initial_lyapunov
            (fun _ : Fin p ↦ σ⁻¹)
            (-EReal.toReal (q_opt(f, g)))
            Hdual
            y0
            yStar := hsublinear
    _ =
        (p : ℝ) / (p + k + 1 : ℝ) *
          ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
            EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) := by
              rw [hinit_eq]

end

/-- For measurable, independent, uniformly sampled block trajectories with finite dual values at
the initial point, optimizer, and sampled successor, suppose the successor dual value and primal
squared distance are integrable. If the squared distance is pointwise at most 2 / σ times the
real dual gap, its expectation satisfies the sublinear dual-rate bound scaled by 2 / σ. -/
lemma expected_primal_sqdist_le_of_dual_gap_bound
    (xStar : E) (k : ℕ)
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ)
    (h_sampled_block_uniform :
      ∀ k (i : Fin p), μ ((sampled_block k) ⁻¹' {i}) = 1 / (p : ℝ≥0∞))
    (hyStar : yStar ∈ Λ*(f, g))
    (hy0_finite : y0 ∈ finite_domain (q(f, g)))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (h_primal_sqdist_integrable :
      Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)) μ)
    (h_dual_value_finite : ∀ ω, y (k + 1) ω ∈ finite_domain (q(f, g)))
    (h_dual_value_integrable :
      Integrable (fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal) μ)
    (h_pointwise :
      ∀ ω,
        ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) ≤
          (2 / (σ : ℝ)) *
            (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal)) :
    μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)] ≤
      2 * (p : ℝ) / ((σ : ℝ) * (p + k + 1 : ℝ)) *
        ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
          EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) :=
by
  have h_gap_integrable :
      Integrable
        (fun ω ↦ EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal) μ := by
    -- Subtracting the constant dual optimum preserves integrability of the sampled dual gap.
    exact (integrable_const (EReal.toReal (q_opt(f, g)))).sub h_dual_value_integrable
  have h_scaled_gap_integrable :
      Integrable
        (fun ω ↦
          (2 / (σ : ℝ)) *
            (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal)) μ := by
    -- The dual gap remains integrable after scaling by `2 / σ`.
    exact h_gap_integrable.const_mul (2 / (σ : ℝ))
  have h_integral_le :
      μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)] ≤
        μ[fun ω ↦
          (2 / (σ : ℝ)) *
            (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal)] := by
    -- Integrate the pointwise primal-vs-dual-gap comparison from the source proof.
    exact
      integral_mono_ae
        h_primal_sqdist_integrable
        h_scaled_gap_integrable
        (Filter.Eventually.of_forall h_pointwise)
  have h_dual_gap_bound :
      EReal.toReal (q_opt(f, g)) - μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal] ≤
        (p : ℝ) / (p + k + 1 : ℝ) *
          ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
            EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) :=
    randomized_dual_block_proximal_gradient_expected_dual_gap_le
      (μ := μ)
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (sampled_block := sampled_block)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_traj := h_traj)
      (h_sampled_block_meas := h_sampled_block_meas)
      (h_sampled_block_indep := h_sampled_block_indep)
      (h_sampled_block_uniform := h_sampled_block_uniform)
      (yStar := yStar)
      (hyStar := hyStar)
      (hy0_finite := hy0_finite)
      (hyStar_finite := hyStar_finite)
      k
      h_dual_value_finite
      h_dual_value_integrable
  have h_scaled_dual_gap_bound :
      (2 / (σ : ℝ)) *
          (EReal.toReal (q_opt(f, g)) - μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal]) ≤
        (2 / (σ : ℝ)) *
          ((p : ℝ) / (p + k + 1 : ℝ) *
            ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
              EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal)) := by
    -- The scalar factor `2 / σ` is nonnegative, so it preserves the expected dual-gap bound.
    have hscale_nonneg : 0 ≤ 2 / (σ : ℝ) := by
      exact div_nonneg (by norm_num) (le_of_lt σ.2)
    exact mul_le_mul_of_nonneg_left h_dual_gap_bound hscale_nonneg
  have h_rhs_rewrite :
      (2 / (σ : ℝ)) *
          ((p : ℝ) / (p + k + 1 : ℝ) *
            ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
              EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal)) =
        2 * (p : ℝ) / ((σ : ℝ) * (p + k + 1 : ℝ)) *
          ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
            EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) := by
    -- The closing constant is just a rearrangement of the deterministic prefactor.
    field_simp
  calc
    μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)]
        ≤
          μ[fun ω ↦
            (2 / (σ : ℝ)) *
              (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal)] :=
      h_integral_le
    _ =
        (2 / (σ : ℝ)) *
          μ[fun ω ↦
            EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal] := by
          rw [integral_const_mul]
    _ =
        (2 / (σ : ℝ)) *
          (EReal.toReal (q_opt(f, g)) - μ[fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal]) := by
          rw [integral_sub (integrable_const (EReal.toReal (q_opt(f, g))))
            h_dual_value_integrable, integral_const]
          simp
    _ ≤
        (2 / (σ : ℝ)) *
          ((p : ℝ) / (p + k + 1 : ℝ) *
            ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
              EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal)) :=
      h_scaled_dual_gap_bound
    _ =
        2 * (p : ℝ) / ((σ : ℝ) * (p + k + 1 : ℝ)) *
          ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
            EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) :=
      h_rhs_rewrite

section

include sampled_block x y h_problem h_traj h_sampled_block_meas h_sampled_block_indep
  h_sampled_block_uniform hyStar hy0_finite hyStar_finite

/-- For trajectories driven by measurable, independent, uniformly sampled blocks, assume finite
dual values at the initial point and optimizer. If the squared distance from the sampled
successor to a primal minimizer is integrable, its expectation is at most the initial block
L² Lyapunov quantity times 2p / (σ (p + k + 1)). -/
theorem randomized_dual_block_proximal_gradient_expected_primal_sqdist_le
    (xStar : E) (hxStar : IsMinOn (f + finite_sum_objective g) Set.univ xStar)
    (k : ℕ)
    (h_primal_sqdist_integrable :
      Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)) μ) :
    μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ)] ≤
      2 * (p : ℝ) / ((σ : ℝ) * (p + k + 1 : ℝ)) *
        ((1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) +
          EReal.toReal (q_opt(f, g)) - (q(f, g) y0).toReal) := by
  have h_dual_value_finite :
      ∀ ω, y (k + 1) ω ∈ finite_domain (q(f, g)) :=
    randomized_dbpg_dual_iterate_mem_finite_domain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (sampled_block := sampled_block)
      (x := x)
      (y := y)
      h_problem
      h_traj
      hy0_finite
      k
  have h_dual_value_integrable :
      Integrable (fun ω ↦ (q(f, g) (y (k + 1) ω)).toReal) μ :=
    randomized_dbpg_dual_value_integrable
      (μ := μ)
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (yStar := yStar)
      (sampled_block := sampled_block)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_traj := h_traj)
      (h_sampled_block_meas := h_sampled_block_meas)
      (h_sampled_block_indep := h_sampled_block_indep)
      (h_sampled_block_uniform := h_sampled_block_uniform)
      (hyStar := hyStar)
      (hy0_finite := hy0_finite)
      (hyStar_finite := hyStar_finite)
      k
  have h_pointwise :
      ∀ ω,
        ‖x (k + 1) ω - xStar‖ ^ (2 : ℕ) ≤
          (2 / (σ : ℝ)) *
            (EReal.toReal (q_opt(f, g)) - (q(f, g) (y (k + 1) ω)).toReal) := by
    intro ω
    -- Apply the pointwise estimate at the sampled successor iterate.
    exact
      dbpg_pointwise_primal_sqdist_le_dual_gap_at_succ
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (yStar := yStar)
        (sampled_block := sampled_block)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_traj := h_traj)
        (hyStar := hyStar)
        (hyStar_finite := hyStar_finite)
        (xStar := xStar)
        (hxStar := hxStar)
        k
        ω
        (h_dual_value_finite ω)
  -- Integrate the pointwise comparison and apply the expected dual-gap bound.
  exact
    expected_primal_sqdist_le_of_dual_gap_bound
      (μ := μ)
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (sampled_block := sampled_block)
      (x := x)
      (y := y)
      (yStar := yStar)
      xStar
      k
      h_problem
      h_traj
      h_sampled_block_meas
      h_sampled_block_indep
      h_sampled_block_uniform
      hyStar
      hy0_finite
      hyStar_finite
      h_primal_sqdist_integrable
      h_dual_value_finite
      h_dual_value_integrable
      h_pointwise

end

end
