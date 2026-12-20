/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.DualBlockConvergence
public import ReasLib.Optimization.Algorithms.ProximalGradient.Cyclic
import ReasLib.Optimization.Algorithms.ProximalGradient.BlockIteration
import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDescent
import ReasLib.Optimization.Duality.LinearComposite
import ReasLib.Analysis.Convex.Subdifferential.Scaling
import ReasLib.Analysis.SpecificLimits.QuadraticRecurrence
public import ReasLib.Algebra.BigOperators.FiniteSum
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence rates for cyclic dual block proximal gradient

Sampling after each full sweep identifies the cyclic dual trajectory with a cyclic
proximal-gradient iteration for the minimization form of the dual objective. A radius
bound on the initial dual superlevel set and the residual estimate at the end of a sweep
give a bound on the dual gap by the maximum of a geometric term and an inverse-iteration
term.

If the primal term has strong convexity modulus `σ`, the same bound multiplied by
`2 / σ` controls the squared distance from the recovered primal point to a minimizer.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open scoped BigOperators BlockUpdate ENNReal Gradient RealInnerProductSpace

noncomputable section

universe u

namespace DualBlockProximalGradient

/-- The geometric-or-sublinear upper bound for cyclic dual block proximal gradient as a function of
the block count `p`, strong convexity modulus `σ`, superlevel radius `R`, initial dual gap,
and outer iteration `k`. -/
def cyclicGapBound
    (p : ℕ) (σ R : PosReal) (initialGap : ℝ) (k : ℕ) : ℝ :=
  max
    (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * initialGap)
    ((8 * (p : ℝ) * ((p + 1 : ℝ) ^ 2) * ((R : ℝ) ^ 2)) /
      ((σ : ℝ) * ((k - 1 : ℕ) : ℝ)))

/-- The cyclic dual gap bound is the maximum of a geometric decay of the initial gap and
a reciprocal decay determined by the block count, strong convexity modulus, and radius. -/
@[simp] theorem cyclicGapBound_apply
    (p : ℕ) (σ R : PosReal) (initialGap : ℝ) (k : ℕ) :
    cyclicGapBound p σ R initialGap k =
      max
        (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * initialGap)
        ((8 * (p : ℝ) * ((p + 1 : ℝ) ^ 2) * ((R : ℝ) ^ 2)) /
          ((σ : ℝ) * ((k - 1 : ℕ) : ℝ))) := rfl

end DualBlockProximalGradient

open DualBlockProximalGradient

section

variable {E : Type u} {p : ℕ}
variable [NeZero p]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
variable [h_problem : IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem f g σ]
variable (y0 : PiLp 2 (fun _ : Fin p ↦ E)) (x : ℕ → E)
variable (y : ℕ → PiLp 2 (fun _ : Fin p ↦ E))
variable (h_trajectory : is_dual_block_proximal_gradient_primal_trajectory f g σ
  (dual_block_proximal_gradient_cyclic_block_index p) y0.ofLp x (fun n ↦ (y n).ofLp))
variable (α0 : PosReal) (h_initial_level : q(f, g) y0.ofLp = (α0 : EReal))
variable (R : PosReal) (h_R : IsSuperlevelRadius f g α0 R)

include h_problem h_trajectory h_initial_level h_R

/-- The prescribed initial dual level
`q(f, g) y0.ofLp = α0` is finite, so the starting dual point belongs to the finite domain of `q`. -/
lemma initialDualPointMemFiniteDomain :
    y0.ofLp ∈ finite_domain (q(f, g)) := by
  -- Rewrite the initial dual value to the finite positive scalar level `α0`.
  refine mem_finite_domain.mpr ?_
  constructor
  · refine mem_effective_domain.mpr ?_
    rw [h_initial_level]
    simp
  · rw [h_initial_level]
    simp

/-- Every dual iterate of the deterministic cyclic DBPG
trajectory stays in the finite domain of the block dual objective `q`. -/
private lemma cyclicDbpgDualIterateMemFiniteDomain
    (n : ℕ) :
    (y n).ofLp ∈ finite_domain (q(f, g)) := by
  -- Propagate finite dual values along the source DBPG recursion one step at a time.
  induction n with
  | zero =>
      simpa [is_dual_block_proximal_gradient_primal_trajectory_zero h_trajectory] using
        initialDualPointMemFiniteDomain
          (σ := σ)
          (f := f)
          (g := g)
          (h_problem := h_problem)
          (y0 := y0)
          (x := x)
          (y := y)
          (h_trajectory := h_trajectory)
          (α0 := α0)
          (h_initial_level := h_initial_level)
          (R := R)
          (h_R := h_R)
  | succ n ihn =>
      exact
        dual_block_primal_y_step_mem_finite_domain
          σ
          f
          g
          h_problem.toIsDualBlockProximalGradientProblem
          ihn
          (is_dual_block_proximal_gradient_primal_trajectory_step h_trajectory n).2

/-- Every optimal dual point has a finite block-dual
objective value. -/
lemma optimalDualPointMemFiniteDomain
    {yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g)) :
    yStar ∈ finite_domain (q(f, g)) := by
  have hy0_finite :
      y0.ofLp ∈ finite_domain (q(f, g)) :=
    initialDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (h_problem := h_problem)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
  have h_problem_dup :
      IsDualBasedProximalGradientProblem
        f
        (PiLp.separableSum g)
        (dual_block_duplication E p).toLinearMap
        σ :=
    (dual_block_problem_to_dual_based_problem
      (σ := σ)
      (f := f)
      (g := g)) h_problem.toIsDualBlockProximalGradientProblem
  have hqStar_ne_top : q(f, g) yStar ≠ ⊤ := by
    -- Compare the source-facing block dual objective with the duplicated-model Chapter 12 dual
    -- objective, which is never `⊤`.
    have hdup_ne_top :
        dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (WithLp.toLp 2 yStar) ≠ ⊤ := by
      simpa using
        dual_objective_ne_top
          (σ := σ)
          (f := f)
          (g := PiLp.separableSum g)
          (A := (dual_block_duplication E p).toLinearMap)
          h_problem_dup
          (WithLp.toLp 2 yStar)
    have hdup_eq :
        dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (WithLp.toLp 2 yStar) =
          q(f, g) yStar := by
      simpa using
        lagrange_dual_objective_primal_eq_dual_objective
          (f := f)
          (g := g)
          (hg_proper := h_problem.g_proper)
          (y := WithLp.toLp 2 yStar)
    intro hqStar_top
    have hdup_top :
        dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (WithLp.toLp 2 yStar) = ⊤ := by
      rw [hdup_eq]
      exact hqStar_top
    exact hdup_ne_top hdup_top
  have hqStar_ne_bot : q(f, g) yStar ≠ ⊥ := by
    have hy0_ne_bot : q(f, g) y0.ofLp ≠ ⊥ := (mem_finite_domain.mp hy0_finite).2
    have hle : q(f, g) y0.ofLp ≤ q(f, g) yStar := by
      calc
        q(f, g) y0.ofLp ≤ q_opt(f, g) :=
          dual_objective_le_dual_problem_value f g y0.ofLp
        _ = q(f, g) yStar := by
          symm
          exact
            dual_objective_eq_of_mem_optimal_set
              f
              g
              hyStar
    intro hbot
    have hy0_eq_bot : q(f, g) y0.ofLp = ⊥ := by
      rw [hbot] at hle
      exact le_antisymm hle bot_le
    exact hy0_ne_bot hy0_eq_bot
  -- Finiteness is exactly the conjunction of not being `⊤` and not being `⊥`.
  exact
    mem_finite_domain.mpr
      ⟨mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hqStar_ne_top), hqStar_ne_bot⟩

/-- At a positive sampled time `p * k` of a cyclic dual block proximal-gradient trajectory,
the squared distance to any primal minimizer is at most `2 / σ` times the real dual gap. -/
lemma cyclicDbpgPrimalSqdist_le_dualGap
    (xStar : E)
    (h_xStar :
      xStar ∈ unconstrained_problem_solutions
        (f + finite_sum_objective g))
    (k : ℕ)
    (hk_pos : 0 < p * k) :
    ‖x (p * k) - xStar‖ ^ 2 ≤
      (2 / (σ : ℝ)) * (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal := by
  rcases h_problem.dual_optimal_set_nonempty with ⟨yStar, hyStar⟩
  have hyStar_finite :
      yStar ∈ finite_domain (q(f, g)) :=
    optimalDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      hyStar
  have hxStar_min :
      IsMinOn
        (f + finite_sum_objective g)
        Set.univ
        xStar := by
    simpa using (mem_unconstrained_problem_solutions_iff.mp h_xStar)
  let xDet : ℕ → Unit → E := fun n _ ↦ x n
  let yDet : ℕ → Unit → Fin p → E := fun n _ ↦ (y n).ofLp
  have h_trajDet :
      ∀ ω : Unit,
        is_dual_block_proximal_gradient_primal_trajectory
          f
          g
          σ
          (dual_block_proximal_gradient_cyclic_block_index p)
          y0.ofLp
          (fun n ↦ xDet n ω)
          (fun n ↦ yDet n ω) := by
    intro ω
    simpa [xDet, yDet] using h_trajectory
  have hy_iter_finite :
      (y (p * k)).ofLp ∈ finite_domain (q(f, g)) :=
    cyclicDbpgDualIterateMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      (p * k)
  have hk_step : p * k - 1 + 1 = p * k :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)
  have hy_step_finite :
      yDet (p * k - 1 + 1) () ∈ finite_domain (q(f, g)) := by
    simpa [yDet, hk_step] using hy_iter_finite
  have hpointwise :
      ‖xDet (p * k - 1 + 1) () - xStar‖ ^ (2 : ℕ) ≤
        (2 / (σ : ℝ)) *
          (EReal.toReal (q_opt(f, g)) -
            (q(f, g) (yDet (p * k - 1 + 1) ())).toReal) := by
    exact
      dbpg_pointwise_primal_sqdist_le_dual_gap_at_succ
        (Ω := Unit)
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0.ofLp)
        (yStar := yStar)
        (sampled_block := fun n _ ↦ dual_block_proximal_gradient_cyclic_block_index p n)
        (x := xDet)
        (y := yDet)
        (h_problem := h_problem.toIsDualBlockProximalGradientProblem)
        (h_traj := h_trajDet)
        (hyStar := hyStar)
        (hyStar_finite := hyStar_finite)
        (xStar := xStar)
        (hxStar := hxStar_min)
        (k := p * k - 1)
        (ω := ())
        hy_step_finite
  calc
    ‖x (p * k) - xStar‖ ^ 2
        = ‖xDet (p * k - 1 + 1) () - xStar‖ ^ (2 : ℕ) := by
            simp [xDet, hk_step]
    _ ≤
        (2 / (σ : ℝ)) *
          (EReal.toReal (q_opt(f, g)) -
            (q(f, g) (yDet (p * k - 1 + 1) ())).toReal) := hpointwise
    _ =
        (2 / (σ : ℝ)) *
          (EReal.toReal (q_opt(f, g)) -
            (q(f, g) (y (p * k)).ofLp).toReal) := by
              simp [yDet, hk_step]
    _ =
        (2 / (σ : ℝ)) *
          (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal := by
            rw [← dual_gap_toReal_eq_of_mem_finite_domain
              (f := f)
              (g := g)
              (yBar := (y (p * k)).ofLp)
              (yStar := yStar)
              hyStar
              hyStar_finite
              hy_iter_finite]

/-- After `p * k + m` cyclic one-block updates, the
active block is the zero-based block `m` whenever `m < p`. -/
private lemma cyclicBlockIndex_mul_add
    (k m : ℕ) (hm : m < p) :
    dual_block_proximal_gradient_cyclic_block_index p (p * k + m) = ⟨m, hm⟩ := by
  -- Reduce the cyclic index to its remainder modulo `p`, then collapse the `p * k` term.
  ext
  rw [dual_block_proximal_gradient_cyclic_block_index_val]
  rw [Nat.add_mod, Nat.mul_mod_right, zero_add]
  simpa using Nat.mod_eq_of_lt hm

/-- The deterministic cyclic dual path agrees with the pathwise randomized block
proximal-gradient recursion on the dual minimization objective, with sample space `Unit`
and the cyclic block schedule. -/
private lemma cyclicDbpg_eqRandomizedMinimizationViewMethod
    (n : ℕ) :
    ∃ hRBPG :
        RandomizedBlockProximalGradientAssumptions
          (DualBlockMinimizationView.smoothTerm f)
          (fun i z ↦ conjugate_function_primal (g i) (-z))
          (fun _ : Fin p ↦ fun w : Fin p → E ↦
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
          (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
          (-EReal.toReal (q_opt(f, g)))
          (fun _ : Fin p ↦ σ⁻¹),
      (y n).ofLp =
        randomized_block_proximal_gradient_method
          hRBPG.toIsBlockProximalGradientProblem
          (hRBPG.interior_effective_domain_point
            ⟨y0.ofLp,
              initial_dual_point_mem_effective_domain_minimization_view
                f
                g
                y0.ofLp
                h_problem.toIsProperExtendedRealFunction
                h_problem.g_proper
                (initialDualPointMemFiniteDomain
                  (σ := σ)
                  (f := f)
                  (g := g)
                  (h_problem := h_problem)
                  (y0 := y0)
                  (x := x)
                  (y := y)
                  (h_trajectory := h_trajectory)
                  (α0 := α0)
                  (h_initial_level := h_initial_level)
                  (R := R)
                  (h_R := h_R))⟩)
          (dual_block_proximal_gradient_cyclic_block_index p)
          n := by
  rcases h_problem.dual_optimal_set_nonempty with ⟨yStar, hyStar⟩
  have hy0_finite :
      y0.ofLp ∈ finite_domain (q(f, g)) :=
    initialDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (h_problem := h_problem)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
  have hyStar_finite :
      yStar ∈ finite_domain (q(f, g)) :=
    optimalDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      hyStar
  let sampledBlockDet : ℕ → Unit → Fin p :=
    fun k _ ↦ dual_block_proximal_gradient_cyclic_block_index p k
  let xDet : ℕ → Unit → E := fun k _ ↦ x k
  let yDet : ℕ → Unit → Fin p → E := fun k _ ↦ (y k).ofLp
  have hTrajDet :
      ∀ ω : Unit,
        is_dual_block_proximal_gradient_primal_trajectory
          f
          g
          σ
          (fun k ↦ sampledBlockDet k ω)
          y0.ofLp
          (fun k ↦ xDet k ω)
          (fun k ↦ yDet k ω) := by
    intro ω
    -- The `Unit` specialization keeps the original cyclic trajectory unchanged.
    simpa [sampledBlockDet, xDet, yDet] using h_trajectory
  let hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹) :=
    dual_block_minimization_view_randomized_assumptions
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0.ofLp)
      (yStar := yStar)
      h_problem.toIsDualBlockProximalGradientProblem
      hyStar
      hy0_finite
      hyStar_finite
  have hy0_eff :
      y0.ofLp ∈ effective_domain (DualBlockMinimizationView.regularizer g) :=
    initial_dual_point_mem_effective_domain_minimization_view
      f
      g
      y0.ofLp
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hy0_finite
  refine ⟨hRBPG, ?_⟩
  -- Specialize the realized-path bridge from Theorem 12.14 to the deterministic `Unit` path.
  simpa [sampledBlockDet, yDet] using
    (randomized_dbpg_realized_minimization_view_method_eq
      (Ω := Unit)
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0.ofLp)
      (sampled_block := sampledBlockDet)
      (x := xDet)
      (y := yDet)
      h_problem.toIsDualBlockProximalGradientProblem
      hTrajDet
      hRBPG
      hy0_eff
      ()
      n)

/-- The minimization-view smooth term is convex because
it is the conjugate `f∗` precomposed with the block-sum linear map. -/
lemma dualBlockMinimizationViewSmoothTermConvex :
    is_convex_function (DualBlockMinimizationView.smoothTerm (p := p) f) := by
  let sumLinearMap : (Fin p → E) →ₗ[ℝ] E :=
    { toFun := fun w ↦ ∑ j : Fin p, w j
      map_add' := by
        intro w z
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro a w
        simp [Finset.smul_sum] }
  -- Pull convexity of `f∗` back along the block-sum linear map.
  simpa [sumLinearMap, DualBlockMinimizationView.smoothTerm_apply] using
    is_convex_function_precompose_linearMap_add
      (f := (conjugate_function_primal f))
      (conjugate_function_closed_and_convex f).2
      sumLinearMap
      0

/-- The dual minimization view satisfies the block proximal-gradient assumptions with the raw
product smoothness constant inherited from the conjugate of the strongly convex primal term. -/
lemma dualBlockMinimizationViewBlockAssumptionsRaw
    {yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g))) :
    ∃ LfRaw : NNReal,
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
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
  let LfRaw : NNReal :=
    Real.toNNReal (1 / (σ : ℝ)) * ‖sumCLM‖₊ ^ (2 : ℕ)
  have hy0_finite :
      y0.ofLp ∈ finite_domain (q(f, g)) :=
    initialDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (h_problem := h_problem)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
  let hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹) :=
    dual_block_minimization_view_randomized_assumptions
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0.ofLp)
      (yStar := yStar)
      h_problem.toIsDualBlockProximalGradientProblem
      hyStar
      hy0_finite
      hyStar_finite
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
  have hsmooth_precompose :
      is_l_smooth_on
        (fun w : Fin p → E ↦ (conjugate_function_primal f (sumCLM w)).toReal)
        Set.univ
        LfRaw := by
    -- The global `1 / σ` smoothness of `f∗` is stable under linear precomposition by the block
    -- sum map.
    simpa [LfRaw] using
      (is_l_smooth_on.precompose_continuousAffineMap
        (φ := sumCLM.toContinuousAffineMap)
        (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
          σ f
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex))
  refine ⟨LfRaw, ?_⟩
  refine
    { toIsBlockProximalGradientProblem := hRBPG.toIsBlockProximalGradientProblem
      f_effective_domain_convex := ?_
      f_toReal_smooth_on_interior_effective_domain := ?_ }
  · -- The minimization-view smooth term is finite everywhere, so its effective domain is all of
    -- block space.
    simpa [hsmooth_domain_univ] using
      (convex_univ : Convex ℝ (Set.univ : Set (Fin p → E)))
  · -- The recursion uses the smoothness constant for the raw product norm.
    simpa [hsmooth_domain_univ, LfRaw, sumCLM, sumLinearMap,
      DualBlockMinimizationView.smoothTerm_apply] using hsmooth_precompose

omit y0 x y h_problem h_trajectory α0 h_initial_level R h_R

/-- Starting from any point, the first `m ≤ p` cyclic
RBPG updates agree with the stage-`m` CBPG inner iterate. -/
private lemma cyclicRbpgPrefix_eqCbpgInnerIterate
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (z : Fin p → E)
    (m : ℕ) (hm : m ≤ p) :
    randomized_block_proximal_gradient_method
        hblock.toIsBlockProximalGradientProblem
        z
        (dual_block_proximal_gradient_cyclic_block_index p)
        m =
      cyclic_block_proximal_gradient_inner_iterate hblock z m := by
  induction m with
  | zero =>
      -- Both owners start from the same base point at stage zero.
      simp
  | succ m ih =>
      have hm_prev : m ≤ p := Nat.le_of_succ_le hm
      have hm_lt : m < p := Nat.lt_of_succ_le hm
      rw [randomized_block_proximal_gradient_method_succ, ih hm_prev]
      have hidx :
          dual_block_proximal_gradient_cyclic_block_index p m = (⟨m, hm_lt⟩ : Fin p) := by
        ext
        rw [dual_block_proximal_gradient_cyclic_block_index_val]
        simpa using Nat.mod_eq_of_lt hm_lt
      rw [hidx]
      -- After the prefix state is identified, the next RBPG update is exactly the CBPG stage step.
      let x' := cyclic_block_proximal_gradient_inner_iterate hblock z m
      calc
        block_coordinate_update x' ⟨m, hm_lt⟩
            (hblock.prox_point (σ⁻¹) ⟨m, hm_lt⟩ x' - x' ⟨m, hm_lt⟩) =
            x' + 𝒰[(⟨m, hm_lt⟩ : Fin p)]
              (hblock.prox_point (σ⁻¹) ⟨m, hm_lt⟩ x' - x' ⟨m, hm_lt⟩) := rfl
        _ = cyclic_block_proximal_gradient_inner_iterate hblock z (m + 1) := by
              symm
              simpa [x'] using
                (cyclic_block_proximal_gradient_inner_iterate_succ
                  (hproblem := hblock)
                  (xk := z)
                  hm_lt)

include y0 x y h_problem h_trajectory α0 h_initial_level R h_R

/-- For the deterministic cyclic schedule, the pathwise
randomized block recursion agrees exactly with the cyclic inner-iterate recursion at every
time `p * k + m`. -/
private lemma cyclicMinimizationIterate_eq_innerIterate
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0_eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (k m : ℕ) (hm : m ≤ p) :
    randomized_block_proximal_gradient_method
        hblock.toIsBlockProximalGradientProblem
        (hblock.interior_effective_domain_point y0_eff)
        (dual_block_proximal_gradient_cyclic_block_index p)
        (p * k + m) =
      cyclic_block_proximal_gradient_inner_iterate
        hblock
        (cyclic_block_proximal_gradient_method
          hblock
          (hblock.interior_effective_domain_point y0_eff)
          k)
        m := by
  let z0 := hblock.interior_effective_domain_point y0_eff
  revert m hm
  induction k with
  | zero =>
      intro m hm
      -- In the base outer cycle, synchronization is exactly the prefix agreement up to stage `m`.
      simpa [z0, Nat.zero_mul, Nat.zero_add] using
        (cyclicRbpgPrefix_eqCbpgInnerIterate
          (σ := σ)
          (f := f)
          (g := g)
          (hblock := hblock)
          (z := z0)
          (m := m)
          (hm := hm))
  | succ k ih =>
      intro m hm
      have houter_prev :
          randomized_block_proximal_gradient_method
              hblock.toIsBlockProximalGradientProblem
              z0
              (dual_block_proximal_gradient_cyclic_block_index p)
              (p * k) =
            cyclic_block_proximal_gradient_method hblock z0 k := by
        simpa [z0] using ih 0 (Nat.zero_le p)
      have hshifted_outer :
          randomized_block_proximal_gradient_method
              hblock.toIsBlockProximalGradientProblem
              z0
              (dual_block_proximal_gradient_cyclic_block_index p)
              (p * (k + 1)) =
            cyclic_block_proximal_gradient_method hblock z0 (k + 1) := by
        calc
          randomized_block_proximal_gradient_method
              hblock.toIsBlockProximalGradientProblem
              z0
              (dual_block_proximal_gradient_cyclic_block_index p)
              (p * (k + 1)) =
              randomized_block_proximal_gradient_method
                hblock.toIsBlockProximalGradientProblem
                (randomized_block_proximal_gradient_method
                  hblock.toIsBlockProximalGradientProblem
                  z0
                  (dual_block_proximal_gradient_cyclic_block_index p)
                  (p * k))
                (fun t ↦ dual_block_proximal_gradient_cyclic_block_index p (p * k + t))
                p := by
                  simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                    (rbpgIterate_add_eq_restart
                      (hcore := hblock.toIsBlockProximalGradientProblem)
                      (z := z0)
                      (schedule := dual_block_proximal_gradient_cyclic_block_index p)
                      (n := p * k)
                      (m := p))
          _ =
              randomized_block_proximal_gradient_method
                hblock.toIsBlockProximalGradientProblem
                (randomized_block_proximal_gradient_method
                  hblock.toIsBlockProximalGradientProblem
                  z0
                  (dual_block_proximal_gradient_cyclic_block_index p)
                  (p * k))
                (dual_block_proximal_gradient_cyclic_block_index p)
                p := by
                  apply rbpgIterate_eq_of_core_prefix_eq
                    (hcore := hblock.toIsBlockProximalGradientProblem)
                    (z := randomized_block_proximal_gradient_method
                      hblock.toIsBlockProximalGradientProblem
                      z0
                      (dual_block_proximal_gradient_cyclic_block_index p)
                      (p * k))
                  intro t ht
                  have ht_lt : t < p := ht
                  have hshift_idx :
                      dual_block_proximal_gradient_cyclic_block_index p (p * k + t) =
                        (⟨t, ht_lt⟩ : Fin p) := by
                    ext
                    rw [dual_block_proximal_gradient_cyclic_block_index_val, Nat.add_mod,
                      Nat.mul_mod_right, zero_add]
                    simpa using Nat.mod_eq_of_lt ht_lt
                  have hbase_idx :
                      dual_block_proximal_gradient_cyclic_block_index p t =
                        (⟨t, ht_lt⟩ : Fin p) := by
                    ext
                    rw [dual_block_proximal_gradient_cyclic_block_index_val]
                    simpa using Nat.mod_eq_of_lt ht_lt
                  calc
                    dual_block_proximal_gradient_cyclic_block_index p (p * k + t) =
                        (⟨t, ht_lt⟩ : Fin p) := hshift_idx
                    _ = dual_block_proximal_gradient_cyclic_block_index p t := by
                      exact hbase_idx.symm
          _ =
              cyclic_block_proximal_gradient_inner_iterate
                hblock
                (randomized_block_proximal_gradient_method
                  hblock.toIsBlockProximalGradientProblem
                  z0
                  (dual_block_proximal_gradient_cyclic_block_index p)
                  (p * k))
                p := by
                  simpa using
                    (cyclicRbpgPrefix_eqCbpgInnerIterate
                      (σ := σ)
                      (f := f)
                      (g := g)
                      (hblock := hblock)
                      (z := randomized_block_proximal_gradient_method
                        hblock.toIsBlockProximalGradientProblem
                        z0
                        (dual_block_proximal_gradient_cyclic_block_index p)
                        (p * k))
                      (m := p)
                      (hm := (le_rfl : p ≤ p)))
          _ =
              cyclic_block_proximal_gradient_inner_iterate
                hblock
                (cyclic_block_proximal_gradient_method hblock z0 k)
                p := by
                  rw [houter_prev]
          _ = cyclic_block_proximal_gradient_method hblock z0 (k + 1) := by
                  rw [cyclic_block_proximal_gradient_method_succ]
      -- Restart at the beginning of the `(k + 1)`-st outer cycle, then compare the first `m`
      -- shifted blocks with the standard cyclic prefix `0,1,...,m-1`.
      calc
        randomized_block_proximal_gradient_method
            hblock.toIsBlockProximalGradientProblem
            z0
            (dual_block_proximal_gradient_cyclic_block_index p)
            (p * (k + 1) + m) =
            randomized_block_proximal_gradient_method
              hblock.toIsBlockProximalGradientProblem
              (randomized_block_proximal_gradient_method
                hblock.toIsBlockProximalGradientProblem
                z0
                (dual_block_proximal_gradient_cyclic_block_index p)
                (p * (k + 1)))
              (fun t ↦ dual_block_proximal_gradient_cyclic_block_index p (p * (k + 1) + t))
              m := by
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                  (rbpgIterate_add_eq_restart
                    (hcore := hblock.toIsBlockProximalGradientProblem)
                    (z := z0)
                    (schedule := dual_block_proximal_gradient_cyclic_block_index p)
                    (n := p * (k + 1))
                    (m := m))
        _ =
            randomized_block_proximal_gradient_method
              hblock.toIsBlockProximalGradientProblem
              (randomized_block_proximal_gradient_method
                hblock.toIsBlockProximalGradientProblem
                z0
                (dual_block_proximal_gradient_cyclic_block_index p)
                (p * (k + 1)))
              (dual_block_proximal_gradient_cyclic_block_index p)
              m := by
                apply rbpgIterate_eq_of_core_prefix_eq
                  (hcore := hblock.toIsBlockProximalGradientProblem)
                  (z := randomized_block_proximal_gradient_method
                    hblock.toIsBlockProximalGradientProblem
                    z0
                    (dual_block_proximal_gradient_cyclic_block_index p)
                    (p * (k + 1)))
                intro t ht
                have ht_lt : t < p := lt_of_lt_of_le ht hm
                have hshift_idx :
                    dual_block_proximal_gradient_cyclic_block_index p (p * (k + 1) + t) =
                      (⟨t, ht_lt⟩ : Fin p) := by
                  ext
                  rw [dual_block_proximal_gradient_cyclic_block_index_val, Nat.add_mod,
                    Nat.mul_mod_right, zero_add]
                  simpa using Nat.mod_eq_of_lt ht_lt
                have hbase_idx :
                    dual_block_proximal_gradient_cyclic_block_index p t =
                      (⟨t, ht_lt⟩ : Fin p) := by
                  ext
                  rw [dual_block_proximal_gradient_cyclic_block_index_val]
                  simpa using Nat.mod_eq_of_lt ht_lt
                calc
                  dual_block_proximal_gradient_cyclic_block_index p (p * (k + 1) + t) =
                      (⟨t, ht_lt⟩ : Fin p) := hshift_idx
                  _ = dual_block_proximal_gradient_cyclic_block_index p t := by
                    exact hbase_idx.symm
        _ =
            randomized_block_proximal_gradient_method
              hblock.toIsBlockProximalGradientProblem
              (cyclic_block_proximal_gradient_method hblock z0 (k + 1))
              (dual_block_proximal_gradient_cyclic_block_index p)
              m := by
                rw [hshifted_outer]
        _ =
            cyclic_block_proximal_gradient_inner_iterate
              hblock
              (cyclic_block_proximal_gradient_method hblock z0 (k + 1))
              m := by
                simpa using
                  (cyclicRbpgPrefix_eqCbpgInnerIterate
                    (σ := σ)
                    (f := f)
                    (g := g)
                    (hblock := hblock)
                    (z := cyclic_block_proximal_gradient_method hblock z0 (k + 1))
                    (m := m)
                    (hm := hm))

/-- At each sampled time `p * k`, the cyclic dual iterate agrees with the cyclic
block proximal-gradient outer iterate of the dual minimization objective on raw tuples. -/
lemma cyclicDbpgSampledOuterIterate_eqCbpgOuterIterate
    {yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g))) :
    ∃ LfRaw : NNReal,
      ∃ hblock :
        BlockProximalGradientAssumptions
          (DualBlockMinimizationView.smoothTerm f)
          (fun i z ↦ conjugate_function_primal (g i) (-z))
          (fun _ : Fin p ↦ fun w : Fin p → E ↦
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
          (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
          (-EReal.toReal (q_opt(f, g)))
          LfRaw
          (fun _ : Fin p ↦ σ⁻¹),
        ∀ k : ℕ,
          (y (p * k)).ofLp =
            cyclic_block_proximal_gradient_method
              hblock
              (hblock.interior_effective_domain_point
                ⟨y0.ofLp,
                  initial_dual_point_mem_effective_domain_minimization_view
                    f
                    g
                    y0.ofLp
                    h_problem.toIsProperExtendedRealFunction
                    h_problem.g_proper
                    (initialDualPointMemFiniteDomain
                      (σ := σ)
                      (f := f)
                      (g := g)
                      (h_problem := h_problem)
                      (y0 := y0)
                      (x := x)
                      (y := y)
                      (h_trajectory := h_trajectory)
                      (α0 := α0)
                      (h_initial_level := h_initial_level)
                      (R := R)
                      (h_R := h_R))⟩)
              k := by
  obtain ⟨LfRaw, hblock⟩ :=
    dualBlockMinimizationViewBlockAssumptionsRaw
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      hyStar
      hyStar_finite
  have hy0_finite :
      y0.ofLp ∈ finite_domain (q(f, g)) :=
    initialDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (h_problem := h_problem)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
  have hy0_eff :
      y0.ofLp ∈ effective_domain (DualBlockMinimizationView.regularizer g) :=
    initial_dual_point_mem_effective_domain_minimization_view
      f
      g
      y0.ofLp
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hy0_finite
  let hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹) :=
    hblock.toRandomizedBlockProximalGradientAssumptions
      (dualBlockMinimizationViewSmoothTermConvex
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R))
  refine ⟨LfRaw, hblock, ?_⟩
  intro k
  calc
    (y (p * k)).ofLp =
        randomized_block_proximal_gradient_method
          hblock.toIsBlockProximalGradientProblem
          (hblock.interior_effective_domain_point ⟨y0.ofLp, hy0_eff⟩)
          (dual_block_proximal_gradient_cyclic_block_index p)
          (p * k) := by
            simpa using
              (randomized_dbpg_realized_minimization_view_method_eq
                (Ω := Unit)
                (σ := σ)
                (f := f)
                (g := g)
                (y0 := y0.ofLp)
                (sampled_block := fun n _ ↦ dual_block_proximal_gradient_cyclic_block_index p n)
                (x := fun n _ ↦ x n)
                (y := fun n _ ↦ (y n).ofLp)
                h_problem.toIsDualBlockProximalGradientProblem
                (by
                  intro ω
                  simpa using h_trajectory)
                hRBPG
                hy0_eff
                ()
                (p * k))
    _ =
        cyclic_block_proximal_gradient_inner_iterate
          hblock
          (cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point ⟨y0.ofLp, hy0_eff⟩)
            k)
          0 := by
            simpa using
              (cyclicMinimizationIterate_eq_innerIterate
                (σ := σ)
                (f := f)
                (g := g)
                (y0 := y0)
                (x := x)
                (y := y)
                (h_problem := h_problem)
                (h_trajectory := h_trajectory)
                (α0 := α0)
                (h_initial_level := h_initial_level)
                (R := R)
                (h_R := h_R)
                hblock
                ⟨y0.ofLp, hy0_eff⟩
                k
                0
                (Nat.zero_le p))
    _ =
        cyclic_block_proximal_gradient_method
          hblock
          (hblock.interior_effective_domain_point ⟨y0.ofLp, hy0_eff⟩)
          k := by
            simp

/-- The continuous linear equivalence from raw block tuples to their Euclidean product. -/
private def blockToPiLp : (Fin p → E) ≃L[ℝ] PiLp 2 (fun _ : Fin p ↦ E) :=
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E))

omit [NeZero p] [FiniteDimensional ℝ E] h_problem h_trajectory h_initial_level h_R in
omit y0 x y α0 R in
/-- The inverse block conversion preserves the norm transported from the Euclidean product. -/
private lemma blockToPiLp_norm_eq (v : Fin p → E) :
    ‖blockToPiLp (E := E) (p := p) v‖ =
      @Norm.norm _ (PiLp.seminormedAddCommGroupToPi 2 (fun _ : Fin p ↦ E)).toNorm v :=
  (PiLp.norm_seminormedAddCommGroupToPi (p := 2) (α := fun _ : Fin p ↦ E) v).symm

omit [NeZero p] [FiniteDimensional ℝ E] h_problem h_trajectory h_initial_level h_R in
omit y0 x y α0 R in
/-- The norm of the sum of the blocks is at most `p` times their Euclidean product norm. -/
private lemma sumBlockNorm_le_p_mul_l2Norm
    (v : Fin p → E) :
    ‖∑ i : Fin p, v i‖ ≤ (p : ℝ) * ‖WithLp.toLp 2 v‖ := by
  -- First bound the norm of the sum by the sum of the coordinate norms.
  calc
    ‖∑ i : Fin p, v i‖ ≤ ∑ i : Fin p, ‖v i‖ := by
      simpa using (norm_sum_le (s := Finset.univ) (f := fun i : Fin p ↦ v i))
    _ ≤ ∑ _i : Fin p, ‖WithLp.toLp 2 v‖ := by
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa [blockToPiLp] using
        (PiLp.norm_apply_le
          ((blockToPiLp (E := E) (p := p)) v)
          i)
    _ = (p : ℝ) * ‖WithLp.toLp 2 v‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The dual superlevel radius also bounds the Euclidean distance from the matching initial
minimization sublevel set to the minimizers. -/
private lemma dualBlockMinimizationViewInitialRadiusBound
    {w : Fin p → E}
    (hw :
      DualBlockMinimizationView.objective f g w ≤
        DualBlockMinimizationView.objective f g y0.ofLp) :
    Metric.infDist (WithLp.toLp 2 w)
      (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) ≤
      R := by
  rcases h_problem.dual_optimal_set_nonempty with ⟨yStar, hyStar⟩
  let yStarLp : PiLp 2 (fun _ : Fin p ↦ E) := WithLp.toLp 2 yStar
  have hyStar_min :
      yStar ∈ unconstrained_problem_solutions (DualBlockMinimizationView.objective f g) := by
    exact
      optimal_dual_point_mem_unconstrained_problem_solutions_minimization_view
        (σ := σ)
        (f := f)
        (g := g)
        h_problem.toIsDualBlockProximalGradientProblem
        hyStar
  have hsuperlevel :
      ((α0 : ℝ) : EReal) ≤ q(f, g) w := by
    have hw_neg :
        -q(f, g) w ≤ -q(f, g) y0.ofLp := by
      -- Rewrite the minimization-view inequality to the source dual objective `q`.
      simpa [dual_block_dual_minimization_view_apply
        (f := f)
        (g := g)
        h_problem.toIsProperExtendedRealFunction
        h_problem.g_proper] using hw
    have hq_le : q(f, g) y0.ofLp ≤ q(f, g) w := by
      exact EReal.neg_le_neg_iff.mp hw_neg
    -- The fixed initial level `q(y⁰) = α₀` is exactly the superlevel threshold from the source.
    rw [h_initial_level] at hq_le
    exact hq_le
  have hpi :
      ‖WithLp.toLp 2 w - yStarLp‖ ≤ (R : ℝ) := by
    -- Apply the source superlevel-radius hypothesis at the current point and the chosen optimizer.
    simpa [yStarLp] using h_R (WithLp.toLp 2 w) yStarLp hsuperlevel (by simpa [yStarLp] using hyStar)
  -- Any one optimal dual point gives the required `infDist` upper bound for the minimization
  -- view.
  exact (Metric.infDist_le_dist_of_mem
    (Set.mem_image_of_mem (WithLp.toLp 2) hyStar_min)).trans (by
      simpa [dist_eq_norm] using hpi)

/-- Cyclic proximal-gradient decrease for the dual minimization objective is at least half
the minimum block constant times the squared Euclidean outer displacement. -/
private lemma dualBlockMinimizationViewOuterStepDecreaseBound
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0_eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (k : ℕ) :
    cbpgStepDecreaseBound
      (fun _ : Fin p ↦ σ⁻¹)
      (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
      (fun m ↦
        WithLp.toLp 2 (cyclic_block_proximal_gradient_method
          hblock
          (hblock.interior_effective_domain_point y0_eff)
          m))
      k := by
  simpa [cbpgStepDecreaseBound] using
    (cbpg_sufficient_decrease_outer_step hblock y0_eff k)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  y0 x y h_problem h_trajectory α0 h_initial_level R h_R in
/-- The minimum and maximum of a constant family of block parameters `σ⁻¹` both equal `σ⁻¹`. -/
lemma cbpgConstantBlockStepsizeExtrema :
    cbpg_min_block_stepsize (fun _ : Fin p ↦ σ⁻¹) = σ⁻¹ ∧
      cbpg_max_block_stepsize (fun _ : Fin p ↦ σ⁻¹) = σ⁻¹ := by
  classical
  constructor
  · -- The finite minimum of a constant family is the shared constant.
    unfold cbpg_min_block_stepsize
    simp
  · -- The finite maximum of the same constant family is again the shared constant.
    rw [cbpg_max_block_stepsize_def]
    simp

/-- With smooth gradient coefficient `p / σ` and constant block coefficient `σ⁻¹`, the
scalar recurrence bound simplifies to the explicit cyclic dual gap bound. -/
private lemma dualBlockMinimizationViewCyclicCoeff_eq_cyclicGapBound
    (initialGap : ℝ) (k : ℕ) :
    max
        (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * initialGap)
        (4 /
          (cbpg_quadratic_gap_constant
            (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
            (fun _ : Fin p ↦ σ⁻¹)
            R *
            (((k - 1 : ℕ) : ℝ)))) =
      cyclicGapBound p σ R initialGap k := by
  have hσ_pos : 0 < (σ : ℝ) := PosReal.coe_pos σ
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  have hLf_nonneg : 0 ≤ (p : ℝ) / (σ : ℝ) := by
    exact div_nonneg (show 0 ≤ (p : ℝ) by exact_mod_cast Nat.zero_le p) hσ_pos.le
  rcases cbpgConstantBlockStepsizeExtrema (σ := σ) (p := p) with ⟨hmin, hmax⟩
  rw [cyclicGapBound_apply, cbpg_quadratic_gap_constant_def, hmin, hmax]
  have hLf :
      ((Real.toNNReal ((p : ℝ) / (σ : ℝ)) : NNReal) : ℝ) = (p : ℝ) / (σ : ℝ) := by
    exact congrArg (fun x : NNReal ↦ (x : ℝ)) (Real.toNNReal_of_nonneg hLf_nonneg)
  rw [hLf]
  have hp_ne : (p : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne p
  have hR_ne : (R : ℝ) ≠ 0 := (PosReal.coe_pos R).ne'
  have hσinv :
      (((σ⁻¹ : PosReal) : ℝ)) = 1 / (σ : ℝ) := by
    simp [PosReal.coe_inv]
  have hsum :
      (p : ℝ) / (σ : ℝ) + (((σ⁻¹ : PosReal) : ℝ)) = ((p + 1 : ℝ) / (σ : ℝ)) := by
    rw [hσinv]
    field_simp [hσ_ne]
  rw [hsum]
  by_cases hk1 : (((k - 1 : ℕ) : ℝ)) = 0
  · -- When `k - 1 = 0`, both sublinear branches are definitionally zero.
    simp [hk1]
  · -- Away from the zero denominator, this is the textbook scalar normalization.
    rw [hσinv]
    field_simp [hσ_ne, hp_ne, hR_ne, hk1]
    ring

/-- The final residual in block `j` is the stage gradient mapping plus the smooth
gradient at the outer successor minus the smooth gradient before updating `j`. -/
def dualBlockMinimizationViewFinalResidual
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (k : ℕ) : Fin p → E :=
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  fun j ↦
    hblock.toIsBlockProximalGradientProblem.gradient_mapping
        (σ⁻¹)
        j
        (cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) j.1) +
      (gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (k + 1) i) -
        gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
          (∑ i : Fin p, cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) j.1 i))

/-- The smooth-gradient drift from the stage point to the
outer successor is controlled by the displayed coefficient `p / σ` times the outer-step norm. -/
private lemma dualBlockGradientDrift_le_outerStep
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (k : ℕ) (j : Fin p) :
    ‖gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
        (∑ i : Fin p,
          cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            (k + 1) i) -
      gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
        (∑ i : Fin p,
          cyclic_block_proximal_gradient_inner_iterate
            hblock
            (cyclic_block_proximal_gradient_method
              hblock
              (hblock.interior_effective_domain_point y0Eff)
              k)
            j.1 i)‖ ≤
      ((p : ℝ) / (σ : ℝ)) *
        ‖WithLp.toLp 2 (cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            k -
          cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            (k + 1))‖ := by
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  let xStage : Fin p → E :=
    cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) j.1
  let φ : E → ℝ := fun z ↦ ((conjugate_function_primal f z).toReal)
  have hsmooth :
      is_l_smooth_on φ Set.univ (Real.toNNReal (1 / (σ : ℝ))) := by
    -- Global `1 / σ` smoothness of `f∗` controls the gradient drift between the two summed
    -- dual points.
    simpa [φ] using
      conjugate_function_primal.isLSmoothOn_of_strongConvexOn σ f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
  have hσ_nonneg : 0 ≤ 1 / (σ : ℝ) := by
    exact div_nonneg (by norm_num) (le_of_lt (PosReal.coe_pos σ))
  have hgrad_base :
      ‖gradient φ (∑ i : Fin p, xCbpg (k + 1) i) -
          gradient φ (∑ i : Fin p, xStage i)‖ ≤
        (1 / (σ : ℝ)) * ‖(∑ i : Fin p, xCbpg (k + 1) i) - ∑ i : Fin p, xStage i‖ := by
    have hgrad :=
      (is_l_smooth_on_iff_forall_norm_sub_le.mp hsmooth).2
        (∑ i : Fin p, xCbpg (k + 1) i)
        (by simp)
        (∑ i : Fin p, xStage i)
        (by simp)
    calc
      ‖gradient φ (∑ i : Fin p, xCbpg (k + 1) i) -
          gradient φ (∑ i : Fin p, xStage i)‖
          ≤ ((Real.toNNReal (1 / (σ : ℝ)) : NNReal) : ℝ) *
              ‖(∑ i : Fin p, xCbpg (k + 1) i) - ∑ i : Fin p, xStage i‖ := hgrad
      _ = (1 / (σ : ℝ)) * ‖(∑ i : Fin p, xCbpg (k + 1) i) - ∑ i : Fin p, xStage i‖ := by
          have hσ_cast :
              (((Real.toNNReal (1 / (σ : ℝ)) : NNReal) : ℝ)) = 1 / (σ : ℝ) := by
            exact congrArg (fun x : NNReal ↦ (x : ℝ)) (Real.toNNReal_of_nonneg hσ_nonneg)
          rw [hσ_cast]
  have hsum :
      ‖(∑ i : Fin p, xCbpg (k + 1) i) - ∑ i : Fin p, xStage i‖ ≤
        (p : ℝ) * ‖WithLp.toLp 2 (xCbpg (k + 1) - xStage)‖ := by
    simpa [xStage, Finset.sum_sub_distrib] using
      (sumBlockNorm_le_p_mul_l2Norm
        (E := E)
        (p := p)
        (v := xCbpg (k + 1) - xStage))
  have hsuffix :
      ‖WithLp.toLp 2 (xCbpg (k + 1) - xStage)‖ ≤ ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
    have hsuffix0 :
        ‖WithLp.toLp 2 (xStage - xCbpg (k + 1))‖ ≤ ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
      simpa [xStage, xCbpg, ← WithLp.toLp_sub] using
        cbpg_suffix_displacement_toPiLp_norm_le_outer_step hblock y0Eff k j
    calc
      ‖WithLp.toLp 2 (xCbpg (k + 1) - xStage)‖ = ‖WithLp.toLp 2 (xStage - xCbpg (k + 1))‖ := by
        simpa only [WithLp.toLp_sub] using
          norm_sub_rev (WithLp.toLp 2 (xCbpg (k + 1))) (WithLp.toLp 2 xStage)
      _ ≤ ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := hsuffix0
  have hscaled_sum :
      (1 / (σ : ℝ)) * ‖(∑ i : Fin p, xCbpg (k + 1) i) - ∑ i : Fin p, xStage i‖ ≤
        (1 / (σ : ℝ)) * ((p : ℝ) * ‖WithLp.toLp 2 (xCbpg (k + 1) - xStage)‖) := by
    exact mul_le_mul_of_nonneg_left hsum hσ_nonneg
  have hscaled_suffix :
      (1 / (σ : ℝ)) * ((p : ℝ) * ‖WithLp.toLp 2 (xCbpg (k + 1) - xStage)‖) ≤
        (1 / (σ : ℝ)) * ((p : ℝ) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖) := by
    have hp_nonneg : 0 ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsuffix hp_nonneg)
      hσ_nonneg
  -- Separate the smoothness estimate from the product-norm and suffix-displacement bridges.
  calc
    ‖gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
        (∑ i : Fin p, xCbpg (k + 1) i) -
      gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
        (∑ i : Fin p, xStage i)‖ ≤
      (1 / (σ : ℝ)) * ‖(∑ i : Fin p, xCbpg (k + 1) i) - ∑ i : Fin p, xStage i‖ := hgrad_base
    _ ≤ (1 / (σ : ℝ)) * ((p : ℝ) * ‖WithLp.toLp 2 (xCbpg (k + 1) - xStage)‖) := hscaled_sum
    _ ≤ (1 / (σ : ℝ)) * ((p : ℝ) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖) := hscaled_suffix
    _ = ((p : ℝ) / (σ : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
      ring

/-- Each final residual coordinate is bounded in norm by `p / σ + σ⁻¹` times the
Euclidean outer-step displacement. -/
private lemma dualBlockResidualCoord_norm_le_outerStep
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (k : ℕ) (j : Fin p) :
    ‖dualBlockMinimizationViewFinalResidual (σ := σ) (f := f) (g := g)
        (LfRaw := LfRaw) hblock y0Eff k j‖ ≤
      (((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) *
        ‖WithLp.toLp 2 (cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            k -
          cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            (k + 1))‖ := by
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  let xStage : Fin p → E :=
    cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) j.1
  have hbefore_eq :
      xStage j = xCbpg k j := by
    exact
      cbpg_auxiliary_iterate_apply_eq_outer_iterate
        hblock
        y0Eff
        k
        j.1
        j
        (le_rfl)
  have hafter_eq :
      cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) (j.1 + 1) j =
        xCbpg (k + 1) j := by
    exact
      cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt
        hblock
        y0Eff
        k
        (j.1 + 1)
        j
        (Nat.lt_succ_self j.1)
        (Nat.succ_le_of_lt j.2)
  have hsucc :
      cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) (j.1 + 1) =
        block_coordinate_update
          xStage
          j
          (hblock.toIsBlockProximalGradientProblem.prox_point (σ⁻¹) j xStage - xStage j) := by
    -- The next inner stage is exactly the owner one-block prox update at block `j`.
    simpa [xStage] using!
      cyclic_block_proximal_gradient_method_inner_succ hblock x0I k j.2
  have hprox :
      hblock.toIsBlockProximalGradientProblem.prox_point (σ⁻¹) j xStage =
        cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) (j.1 + 1) j := by
    have hcoord := congrArg (fun z : Fin p → E ↦ z j) hsucc
    simpa [block_coordinate_update] using hcoord.symm
  have hstage_coord :
      hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage =
        ((σ⁻¹ : PosReal) : ℝ) • (xCbpg k j - xCbpg (k + 1) j) := by
    -- Rewrite the stage residual through the updated block and then transport it to the outer
    -- coordinates.
    calc
      hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage =
          ((σ⁻¹ : PosReal) : ℝ) •
            (xStage j -
              hblock.toIsBlockProximalGradientProblem.prox_point (σ⁻¹) j xStage) := by
        simpa using
          hblock.toIsBlockProximalGradientProblem.gradient_mapping_def
            (σ⁻¹)
            xStage
            j
      _ =
          ((σ⁻¹ : PosReal) : ℝ) •
            (xStage j -
              cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg k) (j.1 + 1) j) := by
        rw [hprox]
      _ = ((σ⁻¹ : PosReal) : ℝ) • (xCbpg k j - xCbpg (k + 1) j) := by
        rw [hbefore_eq, hafter_eq]
  have hstage :
      ‖hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage‖ ≤
        (((σ⁻¹ : PosReal) : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
    calc
      ‖hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage‖ =
          (((σ⁻¹ : PosReal) : ℝ)) * ‖xCbpg k j - xCbpg (k + 1) j‖ := by
        rw [hstage_coord, norm_smul, Real.norm_of_nonneg (le_of_lt (PosReal.coe_pos (σ⁻¹)))]
      _ ≤ (((σ⁻¹ : PosReal) : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
        have hcoord :
            ‖xCbpg k j - xCbpg (k + 1) j‖ ≤ ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
          simpa [Pi.sub_apply, blockToPiLp] using!
            (PiLp.norm_apply_le
              ((blockToPiLp (E := E) (p := p)) (xCbpg k - xCbpg (k + 1)))
              j)
        exact mul_le_mul_of_nonneg_left hcoord (le_of_lt (PosReal.coe_pos (σ⁻¹)))
  have hdrift :
      ‖gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (k + 1) i) -
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)‖ ≤
        ((p : ℝ) / (σ : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
    have hdrift0 :=
      dualBlockGradientDrift_le_outerStep
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hblock
        y0Eff
        k
        j
    simpa [xStage, xCbpg] using hdrift0
  have hsum_bound :
      ‖hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage‖ +
          ‖gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (k + 1) i) -
              gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)‖ ≤
        (((σ⁻¹ : PosReal) : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ +
          ((p : ℝ) / (σ : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
    exact add_le_add hstage hdrift
  -- Separate the stage-residual and smooth-drift contributions before recombining the explicit
  -- coefficient.
  calc
    ‖dualBlockMinimizationViewFinalResidual (σ := σ) (f := f) (g := g)
        (LfRaw := LfRaw) hblock y0Eff k j‖ ≤
      ‖hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage‖ +
        ‖gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (k + 1) i) -
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)‖ := by
      -- Unfold the theorem-local residual only at the final coordinatewise estimate.
      dsimp [dualBlockMinimizationViewFinalResidual, x0I, xCbpg, xStage]
      exact
        norm_add_le
          (hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage)
          (gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (k + 1) i) -
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i))
    _ ≤
        ((((σ⁻¹ : PosReal) : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ +
          ((p : ℝ) / (σ : ℝ)) * ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖) := hsum_bound
    _ =
        (((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) *
          ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ := by
      ring

/-- The squared Euclidean norm of the final residual is bounded by `p (p / σ + σ⁻¹)^2`
times the squared Euclidean outer-step displacement. -/
lemma dualBlockResidual_normSq_le_outerStep
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (k : ℕ) :
    ‖WithLp.toLp 2 (dualBlockMinimizationViewFinalResidual (σ := σ) (f := f) (g := g)
        (LfRaw := LfRaw) hblock y0Eff k)‖ ^ (2 : ℕ) ≤
      (p : ℝ) *
        ((((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) *
        ‖WithLp.toLp 2 (cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            k -
          cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            (k + 1))‖ ^ (2 : ℕ) := by
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  let r : Fin p → E :=
    dualBlockMinimizationViewFinalResidual
      (σ := σ)
      (f := f)
      (g := g)
      (LfRaw := LfRaw)
      hblock
      y0Eff
      k
  let C : ℝ := ((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))
  let s : ℝ := ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖
  have hpilp_sq :
      ‖WithLp.toLp 2 r‖ ^ (2 : ℕ) = ∑ j : Fin p, ‖r j‖ ^ (2 : ℕ) :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin p ↦ E) (WithLp.toLp 2 r)
  have hcoord_sq :
      ∀ j : Fin p, ‖r j‖ ^ (2 : ℕ) ≤ (C * s) ^ (2 : ℕ) := by
    intro j
    exact
      pow_le_pow_left₀
        (norm_nonneg _)
        (dualBlockResidualCoord_norm_le_outerStep
          (σ := σ)
          (f := f)
          (g := g)
          (y0 := y0)
          (x := x)
          (y := y)
          (h_problem := h_problem)
          (h_trajectory := h_trajectory)
          (α0 := α0)
          (h_initial_level := h_initial_level)
          (R := R)
          (h_R := h_R)
          hblock
          y0Eff
          k
          j)
        2
  have hsum :
      Finset.sum Finset.univ (fun j : Fin p ↦ ‖r j‖ ^ (2 : ℕ)) ≤
        Finset.sum Finset.univ (fun _ : Fin p ↦ (C * s) ^ (2 : ℕ)) := by
    -- Sum the uniform coordinatewise residual bound over all blocks.
    exact Finset.sum_le_sum fun j _ ↦ hcoord_sq j
  calc
    ‖WithLp.toLp 2 r‖ ^ (2 : ℕ) = ∑ j : Fin p, ‖r j‖ ^ (2 : ℕ) := hpilp_sq
    _ ≤ Finset.sum Finset.univ (fun _ : Fin p ↦ (C * s) ^ (2 : ℕ)) := hsum
    _ = (p : ℝ) * (C * s) ^ (2 : ℕ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (p : ℝ) * (C ^ (2 : ℕ)) * (s ^ (2 : ℕ)) := by
      rw [pow_two, pow_two]
      ring
    _ =
        (p : ℝ) *
          ((((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) *
          ‖WithLp.toLp 2 (xCbpg k - xCbpg (k + 1))‖ ^ (2 : ℕ) := by
      rfl

/-- At the outer successor, the final residual coordinate minus the current smooth gradient
belongs to the Euclidean subdifferential of the block regularizer. -/
lemma dualBlockResidualCoord_mem_euclideanSubdifferential
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (n : ℕ) (j : Fin p) :
    dualBlockMinimizationViewFinalResidual (σ := σ) (f := f) (g := g)
        (LfRaw := LfRaw) hblock y0Eff n j -
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
            (∑ i : Fin p,
              cyclic_block_proximal_gradient_method
                hblock
                (hblock.interior_effective_domain_point y0Eff)
                (n + 1) i) ∈
      euclideanSubdifferential (fun z : E ↦ conjugate_function_primal (g j) (-z))
        ((cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            (n + 1)) j) := by
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  let xStage : Fin p → E :=
    cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg n) j.1
  let xNext : E :=
    cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg n) (j.1 + 1) j
  have hsucc :
      cyclic_block_proximal_gradient_inner_iterate hblock (xCbpg n) (j.1 + 1) =
        block_coordinate_update
          xStage
          j
          (hblock.toIsBlockProximalGradientProblem.prox_point (σ⁻¹) j xStage - xStage j) := by
    -- The next inner stage is exactly the owner one-block prox update at block `j`.
    simpa [xStage] using!
      cyclic_block_proximal_gradient_method_inner_succ hblock x0I n j.2
  have hprox :
      hblock.toIsBlockProximalGradientProblem.prox_point (σ⁻¹) j xStage = xNext := by
    -- Reading the active coordinate of the one-block update recovers the prox point itself.
    have hcoord := congrArg (fun z : Fin p → E ↦ z j) hsucc
    simpa [xNext, block_coordinate_update] using hcoord.symm
  have hprox_eq :
      prox[((((1 / (σ⁻¹) : PosReal) : EReal) • (fun z : E ↦ conjugate_function_primal (g j) (-z))))]
          (xStage j -
            (1 / (σ⁻¹) : ℝ) •
              gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)) =
        {xNext} := by
    -- The block prox owner already packages the updated coordinate as a singleton prox set.
    have hprox_eq' :=
      hblock.toIsBlockProximalGradientProblem.prox_point_eq_singleton (σ⁻¹) j xStage
    rw [hprox] at hprox_eq'
    simpa [xNext] using hprox_eq'
  have hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (fun z : E ↦ conjugate_function_primal (g j) (-z))
      (hblock.block_g_proper j)
      (hblock.block_g_closed j)
      (hblock.block_g_convex j)
      (1 / (σ⁻¹))
  have hprox_sub :
      InnerProductSpace.toDualMap ℝ E
          ((xStage j -
              (1 / (σ⁻¹) : ℝ) •
                gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)) - xNext) ∈
        strongDualSubdifferential
          ((((1 / (σ⁻¹) : PosReal) : EReal) • (fun z : E ↦ conjugate_function_primal (g j) (-z))))
          xNext := by
    -- Convert the singleton prox description into the standard subgradient certificate.
    exact
      (prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
        ((((1 / (σ⁻¹) : PosReal) : EReal) • (fun z : E ↦ conjugate_function_primal (g j) (-z))))
        hscaled.1
        hscaled.2.2
        (xStage j -
          (1 / (σ⁻¹) : ℝ) •
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i))
        xNext).mp hprox_eq
  have hscaled_sub :
      (InnerProductSpace.toDualMap ℝ E
          (hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage -
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)) :
            Module.Dual ℝ E) ∈
        subdifferential (fun z : E ↦ conjugate_function_primal (g j) (-z)) xNext := by
    let gradStage : E := gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i)
    let residualVec : E :=
      hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage - gradStage
    have hσinv_pos : 0 < (1 / (σ⁻¹) : ℝ) := by
      exact one_div_pos.mpr (PosReal.coe_pos (σ⁻¹))
    have hσinv_ne : (1 / (σ⁻¹) : ℝ) ≠ 0 := by
      exact one_div_ne_zero (PosReal.coe_pos (σ⁻¹)).ne'
    have hσraw_ne : (((σ⁻¹ : PosReal) : ℝ)) ≠ 0 := by
      exact ne_of_gt (PosReal.coe_pos (σ⁻¹))
    have hdisplacement :
        xStage j - xNext =
          (1 / (σ⁻¹) : ℝ) •
            hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage := by
      calc
        xStage j - xNext =
            (1 / (σ⁻¹) : ℝ) • ((((σ⁻¹ : PosReal) : ℝ)) • (xStage j - xNext)) := by
              rw [smul_smul, one_div, inv_mul_cancel₀ hσraw_ne, one_smul]
        _ =
            (1 / (σ⁻¹) : ℝ) •
              hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage := by
                rw [hblock.toIsBlockProximalGradientProblem.gradient_mapping_def (σ⁻¹) xStage j, hprox]
    have hscaled_vec :
        xStage j - (1 / (σ⁻¹) : ℝ) • gradStage - xNext =
          (1 / (σ⁻¹) : ℝ) •
            residualVec := by
      calc
        xStage j - (1 / (σ⁻¹) : ℝ) • gradStage - xNext =
            (xStage j - xNext) - (1 / (σ⁻¹) : ℝ) • gradStage := by
              abel
        _ =
            (1 / (σ⁻¹) : ℝ) •
              hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage -
                (1 / (σ⁻¹) : ℝ) • gradStage := by
                  rw [hdisplacement]
        _ =
            (1 / (σ⁻¹) : ℝ) • residualVec := by
                rw [smul_sub]
    have hscaled_dual :
        (InnerProductSpace.toDualMap ℝ E
          (xStage j - (1 / (σ⁻¹) : ℝ) • gradStage - xNext) : Module.Dual ℝ E) =
          (InnerProductSpace.toDualMap ℝ E ((1 / (σ⁻¹) : ℝ) • residualVec) :
            Module.Dual ℝ E) := by
      exact congrArg (fun v : E ↦ (InnerProductSpace.toDualMap ℝ E v : Module.Dual ℝ E)) hscaled_vec
    have hsub_scaled :
        (InnerProductSpace.toDualMap ℝ E
          ((1 / (σ⁻¹) : ℝ) • residualVec) :
            Module.Dual ℝ E) ∈
          subdifferential
            ((((1 / (σ⁻¹) : PosReal) : EReal) • (fun z : E ↦ conjugate_function_primal (g j) (-z))))
            xNext := by
      -- Rewrite the prox-generated strong-dual certificate into the scaled residual form expected
      -- by the positive-scaling transport lemma.
      rw [mem_strongDualSubdifferential] at hprox_sub
      rw [← hscaled_dual]
      exact hprox_sub
    have htransport :=
      (mem_subdifferential_pos_real_mul_iff
        (fun z : E ↦ conjugate_function_primal (g j) (-z))
        (1 / (σ⁻¹) : ℝ)
        hσinv_pos
        xNext
        (InnerProductSpace.toDualMap ℝ E
          ((1 / (σ⁻¹) : ℝ) • residualVec))).mp
        hsub_scaled
    have hdescale_dual :
        ((1 / (σ⁻¹) : ℝ)⁻¹) •
            (InnerProductSpace.toDualMap ℝ E ((1 / (σ⁻¹) : ℝ) • residualVec) :
              Module.Dual ℝ E) =
          (InnerProductSpace.toDualMap ℝ E residualVec : Module.Dual ℝ E) := by
      have hscalar :
          ((1 / (σ⁻¹) : ℝ)⁻¹) * (1 / (σ⁻¹) : ℝ) = 1 := by
        exact inv_mul_cancel₀ hσinv_ne
      calc
        ((1 / (σ⁻¹) : ℝ)⁻¹) •
            (InnerProductSpace.toDualMap ℝ E ((1 / (σ⁻¹) : ℝ) • residualVec) :
              Module.Dual ℝ E) =
          (InnerProductSpace.toDualMap ℝ E
            (((1 / (σ⁻¹) : ℝ)⁻¹) • ((1 / (σ⁻¹) : ℝ) • residualVec)) :
              Module.Dual ℝ E) := by
                ext z
                simp [InnerProductSpace.toDual_apply_eq_toDualMap_apply, inner_smul_left]
        _ = (InnerProductSpace.toDualMap ℝ E residualVec : Module.Dual ℝ E) := by
              rw [smul_smul, hscalar, one_smul]
    exact hdescale_dual ▸ htransport
  have hstage_mem :
      hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage -
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i) ∈
        euclideanSubdifferential (fun z : E ↦ conjugate_function_primal (g j) (-z)) xNext := by
    -- Pass from the owner dual subgradient to the Euclidean/vector-side subgradient.
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hscaled_sub
  have hafter_eq :
      xNext = xCbpg (n + 1) j := by
    -- The updated coordinate persists until the end of the full outer cycle.
    simpa [xNext, xCbpg] using
      cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt
        hblock
        y0Eff
        n
        (j.1 + 1)
        j
        (Nat.lt_succ_self j.1)
        (Nat.succ_le_of_lt j.2)
  have hresidual_eq :
      dualBlockMinimizationViewFinalResidual (σ := σ) (f := f) (g := g)
          (LfRaw := LfRaw) hblock y0Eff n j -
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal))
              (∑ i : Fin p, xCbpg (n + 1) i) =
        hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage -
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i) := by
    -- After subtracting the final smooth gradient, only the stage residual remains.
    dsimp [dualBlockMinimizationViewFinalResidual, xCbpg, xStage, x0I]
    abel
  have hstage_mem' :
      hblock.toIsBlockProximalGradientProblem.gradient_mapping (σ⁻¹) j xStage -
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xStage i) ∈
        euclideanSubdifferential (fun z : E ↦ conjugate_function_primal (g j) (-z)) (xCbpg (n + 1) j) := by
    simpa [hafter_eq] using hstage_mem
  rw [hresidual_eq]
  exact hstage_mem'

/-- The real objective gap at an outer successor is bounded by the Euclidean residual norm
times the Euclidean distance to any minimizer. -/
private lemma dualBlockObjectiveGap_le_residual_mul_dist
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (n : ℕ)
    {wStar : Fin p → E}
    (hwStar : wStar ∈ unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) :
    let x0I := hblock.interior_effective_domain_point y0Eff
    let xCbpg : ℕ → Fin p → E := fun m ↦
      cyclic_block_proximal_gradient_method hblock x0I m
    let r : Fin p → E :=
      dualBlockMinimizationViewFinalResidual
        (σ := σ)
        (f := f)
        (g := g)
        (LfRaw := LfRaw)
        hblock
        y0Eff
        n
    (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
        (-EReal.toReal (q_opt(f, g))) ≤
      ‖WithLp.toLp 2 r‖ * dist (WithLp.toLp 2 (xCbpg (n + 1))) (WithLp.toLp 2 wStar) := by
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  let r : Fin p → E :=
    dualBlockMinimizationViewFinalResidual
      (σ := σ)
      (f := f)
      (g := g)
      (LfRaw := LfRaw)
      hblock
      y0Eff
      n
  let toPiLp :=
    ContinuousLinearEquiv.symm
      (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E))
  let φ : E → ℝ := fun z ↦ (conjugate_function_primal f z).toReal
  let hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹) :=
    hblock.toRandomizedBlockProximalGradientAssumptions
      (dualBlockMinimizationViewSmoothTermConvex
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R))
  have hxkp1_g :
      xCbpg (n + 1) ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
    -- The theorem-local CBPG outer iterates stay feasible for the blockwise conjugate regularizer.
    simpa [xCbpg] using
      cbpg_auxiliary_iterate_mem_effective_domain hblock y0Eff (n + 1) 0 (Nat.zero_le p)
  have hwStar_g :
      wStar ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
    -- Any minimizer of the minimization view has finite blockwise regularizer value.
    simpa using rbpgMemEffectiveDomain_of_mem_optimal_set hRBPG hwStar
  have hobj_xkp1 :
      DualBlockMinimizationView.objective f g (xCbpg (n + 1)) =
        ((((DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal +
            ∑ j : Fin p, (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal : ℝ)) : EReal) := by
    simpa [DualBlockMinimizationView.objective, DualBlockMinimizationView.regularizer] using
      rbpgObjective_eq_real_sum_of_mem_effective_domain hRBPG hxkp1_g
  have hobj_star :
      DualBlockMinimizationView.objective f g wStar =
        ((((DualBlockMinimizationView.smoothTerm f wStar).toReal +
            ∑ j : Fin p, (conjugate_function_primal (g j) (-wStar j)).toReal : ℝ)) : EReal) := by
    simpa [DualBlockMinimizationView.objective, DualBlockMinimizationView.regularizer] using
      rbpgObjective_eq_real_sum_of_mem_effective_domain hRBPG hwStar_g
  have hopt :
      DualBlockMinimizationView.objective f g wStar =
        (((-EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) := by
    simpa [DualBlockMinimizationView.objective, DualBlockMinimizationView.regularizer] using
      rbpgObjective_eq_optimal_value_of_mem_optimal_set hRBPG hwStar
  have hsum_xkp1 :
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal =
        (DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal +
          ∑ j : Fin p, (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal := by
    simpa using! congrArg EReal.toReal hobj_xkp1
  have hsum_star :
      (DualBlockMinimizationView.smoothTerm f wStar).toReal +
          ∑ j : Fin p, (conjugate_function_primal (g j) (-wStar j)).toReal =
        -EReal.toReal (q_opt(f, g)) := by
    have hstar_eq :
        ((((DualBlockMinimizationView.smoothTerm f wStar).toReal +
              ∑ j : Fin p, (conjugate_function_primal (g j) (-wStar j)).toReal : ℝ)) : EReal) =
          (((-EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) := by
      exact hobj_star.symm.trans hopt
    simpa using! congrArg EReal.toReal hstar_eq
  have hconj_convex : is_convex_function (conjugate_function_primal f) := by
    simpa using
      dual_based_proximal_gradient_dual_F_primal_convex
        (f := f)
        (A := (LinearMap.id : E →ₗ[ℝ] E))
  have hconj_finite :
      ∀ z : E, conjugate_function_primal f z ≠ ⊥ ∧ conjugate_function_primal f z < ⊤ := by
    intro z
    simpa using
      dual_based_proximal_gradient_dual_F_primal_finite_valued
        (σ := σ)
        (f := f)
        (A := (LinearMap.id : E →ₗ[ℝ] E))
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
        z
  have hφ_convex : ConvexOn ℝ (effective_domain (conjugate_function_primal f)) φ := by
    exact
      convexOn_toReal_of_is_convex_function
        hconj_convex
        (fun z _ ↦ (hconj_finite z).1)
  let s : E := ∑ i : Fin p, xCbpg (n + 1) i
  let sStar : E := ∑ i : Fin p, wStar i
  have hs_mem : s ∈ effective_domain (conjugate_function_primal f) := by
    exact mem_effective_domain.mpr (hconj_finite s).2
  have hsStar_mem : sStar ∈ effective_domain (conjugate_function_primal f) := by
    exact mem_effective_domain.mpr (hconj_finite sStar).2
  have hdiffAt : DifferentiableAt ℝ φ s := by
    exact
      (conjugate_function_primal.isLSmoothOn_of_strongConvexOn σ f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex).1
        s
        (by simpa [s] using hs_mem)
  have hsupport :
      φ s - φ sStar ≤ inner ℝ (gradient φ s) (s - sStar) := by
    let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap s sStar
    let ψ : ℝ → ℝ := fun t ↦ φ (line t)
    have hψ_convex :
        ConvexOn ℝ (line ⁻¹' effective_domain (conjugate_function_primal f)) ψ := by
      simpa [ψ, line] using! hφ_convex.comp_affineMap line
    have hψ_zero :
        (0 : ℝ) ∈ line ⁻¹' effective_domain (conjugate_function_primal f) := by
      simpa [line] using hs_mem
    have hψ_one :
        (1 : ℝ) ∈ line ⁻¹' effective_domain (conjugate_function_primal f) := by
      simpa [line] using hsStar_mem
    have hψ_deriv :
        HasDerivAt ψ (inner ℝ (gradient φ s) (sStar - s)) 0 := by
      have hbase :
          HasFDerivAt
            φ
            (fderiv ℝ φ s)
            s := by
        simpa [φ, s] using hdiffAt.hasFDerivAt
      have hline :
          HasDerivAt line (sStar - s) 0 := by
        simpa [line] using
          (show HasDerivAt (AffineMap.lineMap s sStar) (sStar - s) (0 : ℝ) from
            AffineMap.hasDerivAt_lineMap)
      have hcomp :
          HasDerivAt ψ
            (fderiv ℝ φ s (sStar - s))
            0 := by
        have hbase0 :
            HasFDerivAt φ (fderiv ℝ φ s) (line 0) := by
          simpa [line] using hbase
        simpa [ψ, line] using! HasFDerivAt.comp_hasDerivAt (x := 0) hbase0 hline
      have hgrad :
          fderiv ℝ φ s (sStar - s) = inner ℝ (gradient φ s) (sStar - s) := by
        simpa [φ] using
          (show
              fderiv ℝ φ s (sStar - s) = inner ℝ (gradient φ s) (sStar - s)
            from HasGradientAt.fderiv_apply hdiffAt.hasGradientAt)
      rw [hgrad] at hcomp
      exact hcomp
    have hsecant :
        inner ℝ (gradient φ s) (sStar - s) ≤ slope ψ 0 1 := by
      exact hψ_convex.le_slope_of_hasDerivAt hψ_zero hψ_one zero_lt_one hψ_deriv
    have hsecant' :
        inner ℝ (gradient φ s) (sStar - s) ≤ φ sStar - φ s := by
      simpa [ψ, line, slope] using hsecant
    have hflip : s - sStar = -(sStar - s) := by
      abel
    calc
      φ s - φ sStar ≤ -inner ℝ (gradient φ s) (sStar - s) := by
        linarith [hsecant']
      _ = inner ℝ (gradient φ s) (s - sStar) := by
        rw [hflip, inner_neg_right]
  have hsupport_f :
      (DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal -
          (DualBlockMinimizationView.smoothTerm f wStar).toReal ≤
        ∑ i : Fin p,
          inner ℝ
            (gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) s)
            (xCbpg (n + 1) i - wStar i) := by
    have hinner_sum :
        inner ℝ (gradient φ s) (s - sStar) =
          ∑ i : Fin p,
            inner ℝ
              (gradient φ s)
              (xCbpg (n + 1) i - wStar i) := by
      calc
        inner ℝ (gradient φ s) (s - sStar) =
            inner ℝ
              (gradient φ s)
              (∑ i : Fin p, (xCbpg (n + 1) i - wStar i)) := by
          simp [s, sStar, Finset.sum_sub_distrib]
        _ = ∑ i : Fin p, inner ℝ (gradient φ s) (xCbpg (n + 1) i - wStar i) := by
          simpa using
            (inner_sum
              Finset.univ
              (fun i : Fin p ↦ xCbpg (n + 1) i - wStar i)
              (gradient φ s))
    rw [DualBlockMinimizationView.smoothTerm_apply, DualBlockMinimizationView.smoothTerm_apply]
    rw [hinner_sum] at hsupport
    simpa [φ, s, sStar] using hsupport
  have hblock_gap :
      ∀ j : Fin p,
        (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal ≤
          inner ℝ
            (r j -
              gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i))
            (xCbpg (n + 1) j - wStar j) := by
    intro j
    have hxkp1j :
        xCbpg (n + 1) j ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g j) (-z)) := by
      exact
        block_mem_effective_domain_of_mem_separableSum_effective_domain
          (fun i z ↦ conjugate_function_primal (g i) (-z))
          hblock.block_g_proper
          hxkp1_g
          j
    have hxStarj :
        wStar j ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g j) (-z)) := by
      exact
        block_mem_effective_domain_of_mem_separableSum_effective_domain
          (fun i z ↦ conjugate_function_primal (g i) (-z))
          hblock.block_g_proper
          hwStar_g
          j
    have hmem :
        r j -
            gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i) ∈
          euclideanSubdifferential (fun z : E ↦ conjugate_function_primal (g j) (-z)) (xCbpg (n + 1) j) := by
      simpa [r, xCbpg] using
        dualBlockResidualCoord_mem_euclideanSubdifferential
          (σ := σ)
          (f := f)
          (g := g)
          (y0 := y0)
          (x := x)
          (y := y)
          (h_problem := h_problem)
          (h_trajectory := h_trajectory)
          (α0 := α0)
          (h_initial_level := h_initial_level)
          (R := R)
          (h_R := h_R)
          hblock
          y0Eff
          n
          j
    have hsub :
        (InnerProductSpace.toDualMap ℝ E
            (r j -
              gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i)))
            (wStar j - xCbpg (n + 1) j) ≤
          (conjugate_function_primal (g j) (-wStar j)).toReal - (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal := by
      rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hmem
      exact
        subgradient_eval_le_toReal_sub
          (fun z : E ↦ conjugate_function_primal (g j) (-z))
          (xCbpg (n + 1) j)
          (wStar j)
          (fun z hz ↦ (hblock.block_g_proper j).ne_bot z)
          hxkp1j
          hxStarj
          (by simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hmem)
    have hflip :
        wStar j - xCbpg (n + 1) j = -(xCbpg (n + 1) j - wStar j) := by
      abel
    calc
      (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal ≤
          -((InnerProductSpace.toDualMap ℝ E
              (r j -
                gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i)))
              (wStar j - xCbpg (n + 1) j)) := by
            linarith [hsub]
      _ =
          inner ℝ
            (r j -
              gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i))
            (xCbpg (n + 1) j - wStar j) := by
          rw [InnerProductSpace.toDualMap_apply_apply, hflip, inner_neg_right, neg_neg]
  have hsupport_g :
      (∑ j : Fin p, ((conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal)) ≤
        ∑ j : Fin p,
          inner ℝ
            (r j -
              gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i))
            (xCbpg (n + 1) j - wStar j) := by
    exact Finset.sum_le_sum fun j _ ↦ hblock_gap j
  have hsum_residual :
      (∑ i : Fin p,
          inner ℝ
            (gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, xCbpg (n + 1) j))
            (xCbpg (n + 1) i - wStar i)) +
          (∑ j : Fin p,
            inner ℝ
              (r j -
                gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i))
              (xCbpg (n + 1) j - wStar j)) =
        ∑ j : Fin p, inner ℝ (r j) (xCbpg (n + 1) j - wStar j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [inner_sub_left]
    ring
  have hgap_sum :
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) =
        (DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal -
            (DualBlockMinimizationView.smoothTerm f wStar).toReal +
          ∑ j : Fin p,
            ((conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal) := by
    calc
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) =
        (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          ((DualBlockMinimizationView.smoothTerm f wStar).toReal +
            ∑ j : Fin p, (conjugate_function_primal (g j) (-wStar j)).toReal) := by
          rw [hsum_star]
      _ =
        ((DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal +
            ∑ j : Fin p, (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal) -
          ((DualBlockMinimizationView.smoothTerm f wStar).toReal +
            ∑ j : Fin p, (conjugate_function_primal (g j) (-wStar j)).toReal) := by
          rw [hsum_xkp1]
      _ =
        ((DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal -
            (DualBlockMinimizationView.smoothTerm f wStar).toReal) +
          ((∑ j : Fin p, (conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal) -
            (∑ j : Fin p, (conjugate_function_primal (g j) (-wStar j)).toReal)) := by
          ring
      _ =
        (DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal -
            (DualBlockMinimizationView.smoothTerm f wStar).toReal +
          ∑ j : Fin p,
            ((conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal) := by
          rw [Finset.sum_sub_distrib]
  have hsum_gap :
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) ≤
        ∑ j : Fin p, inner ℝ (r j) (xCbpg (n + 1) j - wStar j) := by
    rw [hgap_sum]
    have hpair :
        (DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal -
            (DualBlockMinimizationView.smoothTerm f wStar).toReal +
          ∑ j : Fin p,
            ((conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal) ≤
        (∑ i : Fin p,
            inner ℝ
              (gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, xCbpg (n + 1) j))
              (xCbpg (n + 1) i - wStar i)) +
          (∑ j : Fin p,
            inner ℝ
              (r j -
                gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i))
              (xCbpg (n + 1) j - wStar j)) := by
      linarith [hsupport_f, hsupport_g]
    calc
      (DualBlockMinimizationView.smoothTerm f (xCbpg (n + 1))).toReal -
          (DualBlockMinimizationView.smoothTerm f wStar).toReal +
        ∑ j : Fin p,
          ((conjugate_function_primal (g j) (-(xCbpg (n + 1) j))).toReal - (conjugate_function_primal (g j) (-wStar j)).toReal) ≤
          (∑ i : Fin p,
              inner ℝ
                (gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, xCbpg (n + 1) j))
                (xCbpg (n + 1) i - wStar i)) +
            (∑ j : Fin p,
              inner ℝ
                (r j -
                  gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ i : Fin p, xCbpg (n + 1) i))
                (xCbpg (n + 1) j - wStar j)) := hpair
      _ = ∑ j : Fin p, inner ℝ (r j) (xCbpg (n + 1) j - wStar j) := hsum_residual
  have hinner_residual :
      ∑ j : Fin p, inner ℝ (r j) (xCbpg (n + 1) j - wStar j) =
        inner ℝ (toPiLp r) (toPiLp (xCbpg (n + 1) - wStar)) := by
    symm
    simpa [toPiLp] using
      (PiLp.inner_apply
        (WithLp.toLp 2 r)
        (WithLp.toLp 2 (xCbpg (n + 1) - wStar)))
  have hcs :
      inner ℝ (toPiLp r) (toPiLp (xCbpg (n + 1) - wStar)) ≤
        ‖toPiLp r‖ * ‖toPiLp (xCbpg (n + 1) - wStar)‖ := by
    exact real_inner_le_norm _ _
  have hnorm_dist :
      ‖toPiLp (xCbpg (n + 1) - wStar)‖ =
        dist (WithLp.toLp 2 (xCbpg (n + 1))) (WithLp.toLp 2 wStar) := by
    rw [dist_eq_norm, ← WithLp.toLp_sub] <;> rfl
  simpa [xCbpg, r, toPiLp] using
    (calc
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) ≤
        ∑ j : Fin p, inner ℝ (r j) (xCbpg (n + 1) j - wStar j) := hsum_gap
      _ = inner ℝ (toPiLp r) (toPiLp (xCbpg (n + 1) - wStar)) := hinner_residual
      _ ≤ ‖toPiLp r‖ * ‖toPiLp (xCbpg (n + 1) - wStar)‖ := hcs
      _ = ‖WithLp.toLp 2 r‖ * dist (WithLp.toLp 2 (xCbpg (n + 1))) (WithLp.toLp 2 wStar) := by
        rw [hnorm_dist] <;> rfl)

/-- A Euclidean radius bound on the cyclic outer iterates yields the squared objective-gap
certificate with the explicit gradient coefficient `p / σ`. -/
private lemma dualBlockObjectiveGapSq_le_outerStep
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (hradius :
      ∀ n : ℕ,
        Metric.infDist
            (WithLp.toLp 2 (cyclic_block_proximal_gradient_method
              hblock
              (hblock.interior_effective_domain_point y0Eff)
              (n + 1)))
            (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) ≤
          R)
    (n : ℕ) :
    cbpgObjectiveGapSqBound
      (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
      (fun _ : Fin p ↦ σ⁻¹)
      R
      (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
      (fun m ↦
        WithLp.toLp 2 (cyclic_block_proximal_gradient_method
          hblock
          (hblock.interior_effective_domain_point y0Eff)
          m))
      (-EReal.toReal (q_opt(f, g)))
      n := by
  let x0I := hblock.interior_effective_domain_point y0Eff
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method hblock x0I m
  let r : Fin p → E :=
    dualBlockMinimizationViewFinalResidual
      (σ := σ)
      (f := f)
      (g := g)
      (LfRaw := LfRaw)
      hblock
      y0Eff
      n
  let hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹) :=
    hblock.toRandomizedBlockProximalGradientAssumptions
      (dualBlockMinimizationViewSmoothTermConvex
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R))
  have hxkp1_g :
      xCbpg (n + 1) ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
    -- The theorem-local CBPG outer iterates stay feasible for the blockwise conjugate regularizer.
    simpa [xCbpg] using
      cbpg_auxiliary_iterate_mem_effective_domain hblock y0Eff (n + 1) 0 (Nat.zero_le p)
  have hgap_dist :
      ∀ {wStar : Fin p → E},
        wStar ∈ unconstrained_problem_solutions (DualBlockMinimizationView.objective f g) →
          (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
              (-EReal.toReal (q_opt(f, g))) ≤
            ‖WithLp.toLp 2 r‖ * dist (WithLp.toLp 2 (xCbpg (n + 1))) (WithLp.toLp 2 wStar) := by
    intro wStar hwStar
    simpa [r, xCbpg] using
      dualBlockObjectiveGap_le_residual_mul_dist
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hblock
        y0Eff
        n
        hwStar
  have hgap_inf :
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) ≤
        ‖WithLp.toLp 2 r‖ *
          Metric.infDist
            (WithLp.toLp 2 (xCbpg (n + 1)))
            (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) := by
    have hnorm_nonneg : 0 ≤ ‖WithLp.toLp 2 r‖ := by
      exact norm_nonneg _
    by_cases hzero : ‖WithLp.toLp 2 r‖ = 0
    · rcases hblock.optimal_set_nonempty with ⟨wStar, hwStar⟩
      have hgap_zero :
          (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
              (-EReal.toReal (q_opt(f, g))) ≤ 0 := by
        simpa [hzero] using hgap_dist hwStar
      simpa [hzero] using hgap_zero
    · have hnorm_pos : 0 < ‖WithLp.toLp 2 r‖ := by
        have hne : 0 ≠ ‖WithLp.toLp 2 r‖ := by
          intro hnorm
          exact hzero hnorm.symm
        exact lt_of_le_of_ne hnorm_nonneg hne
      have hscaled_le_dist :
          ∀ {wStar : Fin p → E},
            wStar ∈ unconstrained_problem_solutions (DualBlockMinimizationView.objective f g) →
              ((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
                  (-EReal.toReal (q_opt(f, g)))) / ‖WithLp.toLp 2 r‖ ≤
                dist (WithLp.toLp 2 (xCbpg (n + 1))) (WithLp.toLp 2 wStar) := by
        intro wStar hwStar
        have hgap := hgap_dist hwStar
        exact (div_le_iff₀ hnorm_pos).2 <| by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hgap
      have hscaled_le_infDist :
          ((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
              (-EReal.toReal (q_opt(f, g)))) / ‖WithLp.toLp 2 r‖ ≤
            Metric.infDist
              (WithLp.toLp 2 (xCbpg (n + 1)))
              (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) := by
        exact
          (Metric.le_infDist (hblock.optimal_set_nonempty.image (WithLp.toLp 2))).2 <| by
            rintro _ ⟨wStar, hwStar, rfl⟩
            exact hscaled_le_dist hwStar
      have hmul :
          (((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
                (-EReal.toReal (q_opt(f, g)))) / ‖WithLp.toLp 2 r‖) * ‖WithLp.toLp 2 r‖ ≤
            Metric.infDist
                (WithLp.toLp 2 (xCbpg (n + 1)))
                (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) * ‖WithLp.toLp 2 r‖ := by
        exact
          mul_le_mul_of_nonneg_right hscaled_le_infDist hnorm_nonneg
      simpa [div_eq_mul_inv, hzero, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hgap_radius :
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) ≤
        ‖WithLp.toLp 2 r‖ * (R : ℝ) := by
    have hnorm_nonneg : 0 ≤ ‖WithLp.toLp 2 r‖ := by
      exact norm_nonneg _
    -- The radius hypothesis upgrades `infDist` to the textbook constant `R`.
    calc
      (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) ≤
        ‖WithLp.toLp 2 r‖ *
          Metric.infDist
            (WithLp.toLp 2 (xCbpg (n + 1)))
            (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) := hgap_inf
      _ ≤ ‖WithLp.toLp 2 r‖ * (R : ℝ) := by
        exact mul_le_mul_of_nonneg_left (hradius n) hnorm_nonneg
  have hobj_coe :
      DualBlockMinimizationView.objective f g (xCbpg (n + 1)) =
        ((((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal : ℝ)) : EReal) := by
    -- Feasibility of the current outer iterate gives finiteness of the minimization-view objective.
    exact rbpgObjective_eq_coeToReal_of_mem_effective_domain hRBPG hxkp1_g
  have hobj_ne_bot :
      DualBlockMinimizationView.objective f g (xCbpg (n + 1)) ≠ ⊥ := by
    rw [hobj_coe]
    simp
  have hobj_ne_top :
      DualBlockMinimizationView.objective f g (xCbpg (n + 1)) ≠ ⊤ := by
    rw [hobj_coe]
    simp
  have hgap_nonneg :
      0 ≤
        (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g))) := by
    -- The optimal-value lower bound turns the current real objective gap nonnegative.
    have hlower :
        (((-EReal.toReal (q_opt(f, g))) : ℝ) : EReal) ≤
          DualBlockMinimizationView.objective f g (xCbpg (n + 1)) :=
      hblock.optimal_value_isGLB.1 ⟨xCbpg (n + 1), rfl⟩
    have hreal :
        -EReal.toReal (q_opt(f, g)) ≤
          (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal :=
      EReal.toReal_le_toReal hlower (by simp) hobj_ne_top
    exact sub_nonneg.mpr hreal
  have hgap_sq :
      ((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
            (-EReal.toReal (q_opt(f, g)))) ^ (2 : ℕ) ≤
        ((R : ℝ) ^ (2 : ℕ)) * (‖WithLp.toLp 2 r‖ ^ (2 : ℕ)) := by
    -- Square the radius-controlled residual-gap inequality.
    have hR_nonneg : 0 ≤ (R : ℝ) := le_of_lt (PosReal.coe_pos R)
    nlinarith [hgap_radius, hgap_nonneg, norm_nonneg (WithLp.toLp 2 r), hR_nonneg]
  have hresidual_sq :
      ‖WithLp.toLp 2 r‖ ^ (2 : ℕ) ≤
        (p : ℝ) *
          ((((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) *
          ‖WithLp.toLp 2 (xCbpg n - xCbpg (n + 1))‖ ^ (2 : ℕ) := by
    simpa [r, xCbpg] using
      dualBlockResidual_normSq_le_outerStep
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hblock
        y0Eff
        n
  have hLf_nonneg : 0 ≤ (p : ℝ) / (σ : ℝ) := by
    exact div_nonneg (show 0 ≤ (p : ℝ) by exact_mod_cast Nat.zero_le p) (le_of_lt (PosReal.coe_pos σ))
  have hLf_cast :
      (((Real.toNNReal ((p : ℝ) / (σ : ℝ)) : NNReal) : ℝ)) = (p : ℝ) / (σ : ℝ) := by
    exact congrArg (fun x : NNReal ↦ (x : ℝ)) (Real.toNNReal_of_nonneg hLf_nonneg)
  rcases cbpgConstantBlockStepsizeExtrema (σ := σ) (p := p) with ⟨_hmin, hmax⟩
  rw [cbpgObjectiveGapSqBound, ← WithLp.toLp_sub]
  have hscaled :
      ((R : ℝ) ^ (2 : ℕ)) * (‖WithLp.toLp 2 r‖ ^ (2 : ℕ)) ≤
        ((R : ℝ) ^ (2 : ℕ)) *
          ((p : ℝ) *
            ((((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) *
            ‖WithLp.toLp 2 (xCbpg n - xCbpg (n + 1))‖ ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hresidual_sq (sq_nonneg (R : ℝ))
  calc
    ((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
          (-EReal.toReal (q_opt(f, g)))) ^ (2 : ℕ) ≤
      ((R : ℝ) ^ (2 : ℕ)) * (‖WithLp.toLp 2 r‖ ^ (2 : ℕ)) := hgap_sq
    _ ≤
      ((R : ℝ) ^ (2 : ℕ)) *
        ((p : ℝ) *
          ((((p : ℝ) / (σ : ℝ)) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) *
          ‖WithLp.toLp 2 (xCbpg n - xCbpg (n + 1))‖ ^ (2 : ℕ)) := hscaled
    _ =
      (p : ℝ) *
        ((((Real.toNNReal ((p : ℝ) / (σ : ℝ)) : NNReal) : ℝ) +
            ((cbpg_max_block_stepsize (fun _ : Fin p ↦ σ⁻¹) : PosReal) : ℝ)) ^ (2 : ℕ)) *
        ((R : ℝ) ^ (2 : ℕ)) *
        ‖WithLp.toLp 2 (xCbpg n - xCbpg (n + 1))‖ ^ (2 : ℕ) := by
          rw [hLf_cast, hmax]
          ring
    _ =
      (p : ℝ) *
        ((((Real.toNNReal ((p : ℝ) / (σ : ℝ)) : NNReal) : ℝ) +
            ((cbpg_max_block_stepsize (fun _ : Fin p ↦ σ⁻¹) : PosReal) : ℝ)) ^ (2 : ℕ)) *
        ((R : ℝ) ^ (2 : ℕ)) *
        ‖WithLp.toLp 2 (cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            n -
          cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            (n + 1))‖ ^ (2 : ℕ) := by
          rfl

/-- The squared gap certificate and sufficient decrease imply a scalar quadratic recurrence
for the real minimization gap on cyclic outer iterates. -/
private lemma dualBlockMinimizationGap_stepRecurrence
    {LfRaw : NNReal}
    (hblock :
      BlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ conjugate_function_primal (g i) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          gradient (fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        LfRaw
        (fun _ : Fin p ↦ σ⁻¹))
    (y0Eff : effective_domain (DualBlockMinimizationView.regularizer g))
    (hGapSq :
      ∀ n : ℕ,
        cbpgObjectiveGapSqBound
          (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
          (fun _ : Fin p ↦ σ⁻¹)
          R
          (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
          (fun m ↦
            WithLp.toLp 2 (cyclic_block_proximal_gradient_method
              hblock
              (hblock.interior_effective_domain_point y0Eff)
              m))
          (-EReal.toReal (q_opt(f, g)))
          n)
    (hstep :
      ∀ n : ℕ,
        cbpgStepDecreaseBound
          (fun _ : Fin p ↦ σ⁻¹)
          (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
          (fun m ↦
            WithLp.toLp 2 (cyclic_block_proximal_gradient_method
              hblock
              (hblock.interior_effective_domain_point y0Eff)
              m))
          n)
    (n : ℕ) :
    let Δ : ℕ → ℝ := fun m ↦
      (DualBlockMinimizationView.objective f g
          (cyclic_block_proximal_gradient_method
            hblock
            (hblock.interior_effective_domain_point y0Eff)
            m)).toReal -
        (-EReal.toReal (q_opt(f, g)))
    Δ n - Δ (n + 1) ≥
      cbpg_quadratic_gap_constant
        (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
        (fun _ : Fin p ↦ σ⁻¹)
        R * (Δ (n + 1) ^ (2 : ℕ)) := by
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method
      hblock
      (hblock.interior_effective_domain_point y0Eff)
      m
  let Δ : ℕ → ℝ := fun m ↦
    (DualBlockMinimizationView.objective f g (xCbpg m)).toReal -
      (-EReal.toReal (q_opt(f, g)))
  let c : ℝ :=
    cbpg_quadratic_gap_constant
      (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
      (fun _ : Fin p ↦ σ⁻¹)
      R
  have hdropE :
      DualBlockMinimizationView.objective f g (xCbpg n) -
          DualBlockMinimizationView.objective f g (xCbpg (n + 1)) ≥
        (((c *
            (((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
                (-EReal.toReal (q_opt(f, g)))) ^ (2 : ℕ))) : ℝ) : EReal) := by
    -- Compose the explicit gap-square certificate with the sufficient-decrease estimate from
    -- Lemma 11.6.
    exact
      cbpg_step_decrease_ge_sq_objective_gap
        (Lf := Real.toNNReal ((p : ℝ) / (σ : ℝ)))
        (Li := fun _ : Fin p ↦ σ⁻¹)
        (F := fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦
          DualBlockMinimizationView.objective f g w.ofLp)
        (x := fun m ↦ WithLp.toLp 2 (xCbpg m))
        (FOpt := -EReal.toReal (q_opt(f, g)))
        R
        n
        (hGapSq n)
        (hstep n)
  have hdropR :
      (DualBlockMinimizationView.objective f g (xCbpg n)).toReal -
          (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal ≥
        c *
          (((DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal -
              (-EReal.toReal (q_opt(f, g)))) ^ (2 : ℕ)) := by
    -- Rewrite the finite EReal objective drop as the matching real subtraction.
    rw [cbpg_objective_gap_eq_coe_toReal_sub hblock y0Eff n] at hdropE
    exact EReal.coe_le_coe_iff.mp hdropE
  -- Expanding `Δ` shows that the common optimal-value offset cancels on the left-hand side.
  simpa [xCbpg, Δ, c, pow_two] using hdropR

/-- The real gap of the cyclic minimization outer sequence equals the dual gap at sampled time `p * k`. -/
private lemma dualBlockMinimizationViewGap_eqSampledDualGap
    {yStar : Fin p → E} {xCbpg : ℕ → Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (houter : ∀ n : ℕ, (y (p * n)).ofLp = xCbpg n)
    (n : ℕ) :
    (DualBlockMinimizationView.objective f g (xCbpg n)).toReal -
        (-EReal.toReal (q_opt(f, g))) =
      (q_opt(f, g) - q(f, g) (y (p * n)).ofLp).toReal := by
  have hy_iter_finite :
      (y (p * n)).ofLp ∈ finite_domain (q(f, g)) :=
    cyclicDbpgDualIterateMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      (p * n)
  -- Rewrite the minimization-view gap through the sampled cyclic iterate and apply the fixed
  -- Chapter 12 gap bridge `Hdual = -q`.
  rw [(houter n).symm]
  exact
    dual_block_minimization_view_gap_toReal_eq_dual_gap
      (f := f)
      (g := g)
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hyStar
      hyStar_finite
      hy_iter_finite

/-- The real minimization objective gap on the matched cyclic outer sequence is nonnegative. -/
private lemma dualBlockMinimizationViewGapNonnegOnOuterSequence
    {yStar : Fin p → E} {xCbpg : ℕ → Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (houter : ∀ n : ℕ, (y (p * n)).ofLp = xCbpg n)
    (n : ℕ) :
    0 ≤
      (DualBlockMinimizationView.objective f g (xCbpg n)).toReal -
        (-EReal.toReal (q_opt(f, g))) := by
  have hy_iter_finite :
      (y (p * n)).ofLp ∈ finite_domain (q(f, g)) :=
    cyclicDbpgDualIterateMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      (p * n)
  -- First rewrite to the sampled source-facing dual gap, then use `q(y) ≤ q_opt`.
  rw [dualBlockMinimizationViewGap_eqSampledDualGap
    (σ := σ)
    (f := f)
    (g := g)
    (y0 := y0)
    (x := x)
    (y := y)
    (h_problem := h_problem)
    (h_trajectory := h_trajectory)
    (α0 := α0)
    (h_initial_level := h_initial_level)
    (R := R)
    (h_R := h_R)
    hyStar
    hyStar_finite
    houter
    n]
  rw [dual_gap_toReal_eq_of_mem_finite_domain
    (f := f)
    (g := g)
    (yBar := (y (p * n)).ofLp)
    (yStar := yStar)
    hyStar
    hyStar_finite
    hy_iter_finite]
  have hqOpt_ne_top : q_opt(f, g) ≠ ⊤ := by
    rw [← dual_objective_eq_of_mem_optimal_set
      f g hyStar]
    exact (mem_finite_domain.mp hyStar_finite).1.ne
  have hy_iter_ne_bot : q(f, g) (y (p * n)).ofLp ≠ ⊥ :=
    (mem_finite_domain.mp hy_iter_finite).2
  exact sub_nonneg.mpr <|
    EReal.toReal_le_toReal
      (dual_objective_le_dual_problem_value f g (y (p * n)).ofLp)
      hy_iter_ne_bot
      hqOpt_ne_top

/-- For a cyclic dual block proximal-gradient trajectory with initial superlevel radius `R`,
the dual gap at time `p * k` for `k ≥ 2` satisfies the geometric-or-sublinear bound. -/
theorem cyclic_dual_gap_le_max_geometric_or_sublinear (k : ℕ) (hk : 2 ≤ k) :
    (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal ≤
      cyclicGapBound p σ R (q_opt(f, g) - q(f, g) y0.ofLp).toReal k := by
  rcases h_problem.dual_optimal_set_nonempty with ⟨yStar, hyStar⟩
  have hyStar_finite :
      yStar ∈ finite_domain (q(f, g)) :=
    optimalDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      hyStar
  rcases
      cyclicDbpgSampledOuterIterate_eqCbpgOuterIterate
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hyStar
        hyStar_finite with
    ⟨LfRaw, hblock, houter⟩
  have hy0_finite :
      y0.ofLp ∈ finite_domain (q(f, g)) :=
    initialDualPointMemFiniteDomain
      (σ := σ)
      (f := f)
      (g := g)
      (h_problem := h_problem)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
  have hy0_eff :
      y0.ofLp ∈ effective_domain (DualBlockMinimizationView.regularizer g) :=
    initial_dual_point_mem_effective_domain_minimization_view
      f
      g
      y0.ofLp
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hy0_finite
  let y0Eff : effective_domain (DualBlockMinimizationView.regularizer g) :=
    ⟨y0.ofLp, hy0_eff⟩
  let xCbpg : ℕ → Fin p → E := fun m ↦
    cyclic_block_proximal_gradient_method
      hblock
      (hblock.interior_effective_domain_point y0Eff)
      m
  have hstep :
      cbpgStepDecreaseBound
        (fun _ : Fin p ↦ σ⁻¹)
        (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
        (fun m ↦ WithLp.toLp 2 (xCbpg m))
        k :=
    dualBlockMinimizationViewOuterStepDecreaseBound
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      hblock
      y0Eff
      k
  have hstep_all :
      ∀ n : ℕ,
        cbpgStepDecreaseBound
          (fun _ : Fin p ↦ σ⁻¹)
          (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
          (fun m ↦ WithLp.toLp 2 (xCbpg m))
          n := by
    intro n
    -- The same sufficient-decrease estimate holds at every outer step of the local CBPG
    -- trajectory.
    exact
      dualBlockMinimizationViewOuterStepDecreaseBound
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hblock
        y0Eff
        n
  have houter_antitone :
      Antitone (fun m ↦ DualBlockMinimizationView.objective f g (xCbpg m)) := by
    refine antitone_nat_of_succ_le ?_
    intro n
    let j0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    have hgap_nonneg :
        0 ≤
          (DualBlockMinimizationView.objective f g (xCbpg n)).toReal -
            (DualBlockMinimizationView.objective f g (xCbpg (n + 1))).toReal :=
      (cbpg_objective_gap_real_bounds hblock y0Eff n j0).1
    have hdrop_nonneg :
        (0 : EReal) ≤
          DualBlockMinimizationView.objective f g (xCbpg n) -
            DualBlockMinimizationView.objective f g (xCbpg (n + 1)) := by
      rw [cbpg_objective_gap_eq_coe_toReal_sub hblock y0Eff n]
      exact_mod_cast hgap_nonneg
    have hfinite_n :
        DualBlockMinimizationView.objective f g (xCbpg n) ≠ ⊤ ∨
          DualBlockMinimizationView.objective f g (xCbpg (n + 1)) ≠ ⊤ := by
      exact Or.inl (cbpg_objective_value_finite hblock y0Eff n).1
    have hfinite_bot :
        DualBlockMinimizationView.objective f g (xCbpg n) ≠ ⊥ ∨
          DualBlockMinimizationView.objective f g (xCbpg (n + 1)) ≠ ⊥ := by
      exact Or.inl (cbpg_objective_value_finite hblock y0Eff n).2
    exact (EReal.sub_nonneg hfinite_n hfinite_bot).mp hdrop_nonneg
  have hradius :
      ∀ n : ℕ,
        Metric.infDist
            (WithLp.toLp 2 (xCbpg (n + 1)))
            (WithLp.toLp 2 '' unconstrained_problem_solutions (DualBlockMinimizationView.objective f g)) ≤
          R := by
    intro n
    -- The CBPG outer objective is antitone, so every later outer iterate stays in the initial
    -- minimization-view sublevel controlled by Assumption 12.16.
    refine dualBlockMinimizationViewInitialRadiusBound
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      ?_
    simpa [xCbpg] using houter_antitone (Nat.zero_le (n + 1))
  let Δ : ℕ → ℝ := fun n ↦
    (DualBlockMinimizationView.objective f g (xCbpg n)).toReal -
      (-EReal.toReal (q_opt(f, g)))
  have hGapSq :
      ∀ n : ℕ,
        cbpgObjectiveGapSqBound
          (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
          (fun _ : Fin p ↦ σ⁻¹)
          R
          (fun w : PiLp 2 (fun _ : Fin p ↦ E) ↦ DualBlockMinimizationView.objective f g w.ofLp)
          (fun m ↦ WithLp.toLp 2 (xCbpg m))
          (-EReal.toReal (q_opt(f, g)))
          n := by
    intro n
    -- The only nontrivial Chapter 11 input is isolated in the dedicated theorem-local support
    -- lemma above.
    simpa [xCbpg] using
      dualBlockObjectiveGapSq_le_outerStep
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hblock
        y0Eff
        hradius
        n
  have hrecurrence :
      ∀ n : ℕ,
        Δ n - Δ (n + 1) ≥
          cbpg_quadratic_gap_constant
            (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
            (fun _ : Fin p ↦ σ⁻¹)
            R * (Δ (n + 1) ^ (2 : ℕ)) := by
    intro n
    -- With the objective-gap-square certificate isolated, the recurrence is the standard
    -- Chapter 11 decrease step.
    simpa [Δ, xCbpg] using
      dualBlockMinimizationGap_stepRecurrence
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        (hblock := hblock)
        (y0Eff := y0Eff)
        (hGapSq := hGapSq)
        (hstep := hstep_all)
        (n := n)
  have hnonneg :
      ∀ n : ℕ, 0 ≤ Δ n := by
    intro n
    -- Nonnegativity is transported once from the sampled source-facing dual gap.
    simpa [Δ, xCbpg] using
      dualBlockMinimizationViewGapNonnegOnOuterSequence
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        hyStar
        hyStar_finite
        houter
        n
  let c : ℝ :=
    cbpg_quadratic_gap_constant
      (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
      (fun _ : Fin p ↦ σ⁻¹)
      R
  have hc_pos : 0 < c := by
    have hσ_pos : 0 < (σ : ℝ) := PosReal.coe_pos σ
    have hLf_nonneg : 0 ≤ (p : ℝ) / (σ : ℝ) := by
      exact div_nonneg (show 0 ≤ (p : ℝ) by exact_mod_cast Nat.zero_le p) hσ_pos.le
    have hp_pos : 0 < (p : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    rcases cbpgConstantBlockStepsizeExtrema (σ := σ) (p := p) with ⟨hmin, hmax⟩
    dsimp [c]
    rw [hmin, hmax]
    rw [max_eq_left hLf_nonneg]
    have hsum_pos :
        0 < (p : ℝ) / (σ : ℝ) + (((σ⁻¹ : PosReal) : ℝ)) := by
      exact add_pos (div_pos hp_pos hσ_pos) (PosReal.coe_pos (σ⁻¹))
    have hfront_pos : 0 < 2 * (p : ℝ) := by
      positivity
    have hsq_pos :
        0 < (((p : ℝ) / (σ : ℝ) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) := by
      positivity
    have hR_sq_pos : 0 < ((R : ℝ) ^ (2 : ℕ)) := by
      have hR_pos : 0 < (R : ℝ) := PosReal.coe_pos R
      nlinarith [sq_pos_of_pos hR_pos]
    have hden_left_pos :
        0 <
          2 * (p : ℝ) *
            (((p : ℝ) / (σ : ℝ) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) := by
      exact mul_pos hfront_pos hsq_pos
    have hden_pos :
        0 <
          2 * (p : ℝ) *
            (((p : ℝ) / (σ : ℝ) + (((σ⁻¹ : PosReal) : ℝ))) ^ (2 : ℕ)) *
            ((R : ℝ) ^ (2 : ℕ)) := by
      exact mul_pos hden_left_pos hR_sq_pos
    exact div_pos (PosReal.coe_pos (σ⁻¹)) hden_pos
  let γ : PosReal := ⟨c⁻¹, inv_pos.mpr hc_pos⟩
  have hrecurrence_gamma :
      ∀ n : ℕ, Δ n - Δ (n + 1) ≥ (1 / (γ : ℝ)) * (Δ (n + 1) ^ (2 : ℕ)) := by
    intro n
    -- Package the same recurrence with the reciprocal parameter expected by Lemma 11.7.
    simpa [γ, c, one_div] using hrecurrence n
  have hmain :
      Δ k ≤
        max
          (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * Δ 0)
          (4 * (γ : ℝ) / (((k - 1 : ℕ) : ℝ))) :=
    QuadraticStepRecurrence.le_max_geometric_or_sublinear
      (a := Δ)
      (γ := (γ : ℝ)) (hγ := PosReal.coe_pos γ)
      hnonneg
      hrecurrence_gamma
      hk
  have hΔ0 :
      Δ 0 = (q_opt(f, g) - q(f, g) y0.ofLp).toReal := by
    -- The initial outer iterate is exactly the source initial dual point `y0`.
    calc
      Δ 0 =
          (q_opt(f, g) - q(f, g) (y (p * 0)).ofLp).toReal := by
            simpa [Δ, xCbpg] using
              dualBlockMinimizationViewGap_eqSampledDualGap
                (σ := σ)
                (f := f)
                (g := g)
                (y0 := y0)
                (x := x)
                (y := y)
                (h_problem := h_problem)
                (h_trajectory := h_trajectory)
                (α0 := α0)
                (h_initial_level := h_initial_level)
                (R := R)
                (h_R := h_R)
                hyStar
                hyStar_finite
                houter
                0
      _ = (q_opt(f, g) - q(f, g) (y 0).ofLp).toReal := by simp
      _ = (q_opt(f, g) - q(f, g) y0.ofLp).toReal := by
            simpa [is_dual_block_proximal_gradient_primal_trajectory_zero h_trajectory]
  have hγcoeff :
      4 * (γ : ℝ) / (((k - 1 : ℕ) : ℝ)) = 4 / (c * (((k - 1 : ℕ) : ℝ)) ) := by
    have hk1_nat : 1 ≤ k - 1 := by
      omega
    have hk1_ne : (((k - 1 : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk1_nat)
    have hc_ne : c ≠ 0 := hc_pos.ne'
    dsimp [γ]
    field_simp [hc_ne, hk1_ne]
  -- The main theorem now only rewrites the recurrence output back to the sampled dual gap and the
  -- textbook coefficient owner `cyclicGapBound`.
  calc
    (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal = Δ k := by
      symm
      simpa [Δ, xCbpg] using
        dualBlockMinimizationViewGap_eqSampledDualGap
          (σ := σ)
          (f := f)
          (g := g)
          (y0 := y0)
          (x := x)
          (y := y)
          (h_problem := h_problem)
          (h_trajectory := h_trajectory)
          (α0 := α0)
          (h_initial_level := h_initial_level)
          (R := R)
          (h_R := h_R)
          hyStar
          hyStar_finite
          houter
          k
    _ ≤
        max
          (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * Δ 0)
          (4 * (γ : ℝ) / (((k - 1 : ℕ) : ℝ))) := hmain
    _ =
        max
          (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
            (q_opt(f, g) - q(f, g) y0.ofLp).toReal)
          (4 / (c * (((k - 1 : ℕ) : ℝ)))) := by
            rw [hΔ0, hγcoeff]
    _ =
        max
          (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
            (q_opt(f, g) - q(f, g) y0.ofLp).toReal)
          (4 /
            (cbpg_quadratic_gap_constant
              (Real.toNNReal ((p : ℝ) / (σ : ℝ)))
              (fun _ : Fin p ↦ σ⁻¹)
              R *
              (((k - 1 : ℕ) : ℝ)))) := by
                rfl
    _ =
        cyclicGapBound p σ R (q_opt(f, g) - q(f, g) y0.ofLp).toReal k := by
          exact
            dualBlockMinimizationViewCyclicCoeff_eq_cyclicGapBound
              (σ := σ)
              (f := f)
              (g := g)
              (y0 := y0)
              (x := x)
              (y := y)
              (h_problem := h_problem)
              (h_trajectory := h_trajectory)
              (α0 := α0)
              (h_initial_level := h_initial_level)
              (p := p)
              (R := R)
              (h_R := h_R)
              (initialGap := (q_opt(f, g) - q(f, g) y0.ofLp).toReal)
              (k := k)

/-- For a cyclic dual block proximal-gradient trajectory with initial superlevel radius `R`,
the squared distance from the primal iterate at time `p * k` for `k ≥ 2` to any
primal minimizer is bounded by `2 / σ` times the geometric-or-sublinear gap bound. -/
theorem cyclic_primal_sqdist_le_max_geometric_or_sublinear
    (xStar : E)
    (h_xStar :
      xStar ∈ unconstrained_problem_solutions
        (f + finite_sum_objective g))
    (k : ℕ) (hk : 2 ≤ k) :
    ‖x (p * k) - xStar‖ ^ 2 ≤
      (2 / (σ : ℝ)) *
        cyclicGapBound p σ R (q_opt(f, g) - q(f, g) y0.ofLp).toReal k := by
  -- First bound the sampled primal distance by the same-iterate dual gap.
  have hsqdist :
      ‖x (p * k) - xStar‖ ^ 2 ≤
        (2 / (σ : ℝ)) * (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal :=
    cyclicDbpgPrimalSqdist_le_dualGap
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      xStar
      h_xStar
      k
      (Nat.mul_pos
        (Nat.pos_of_ne_zero (NeZero.ne p))
        (lt_of_lt_of_le zero_lt_two hk))
  -- Then insert the dual-gap rate from part (1) and preserve the inequality under the positive
  -- scalar factor `2 / σ`.
  have hgap :
      (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal ≤
        cyclicGapBound p σ R (q_opt(f, g) - q(f, g) y0.ofLp).toReal k :=
    cyclic_dual_gap_le_max_geometric_or_sublinear
      (σ := σ)
      (f := f)
      (g := g)
      (y0 := y0)
      (x := x)
      (y := y)
      (h_problem := h_problem)
      (h_trajectory := h_trajectory)
      (α0 := α0)
      (h_initial_level := h_initial_level)
      (R := R)
      (h_R := h_R)
      k
      hk
  have hfactor_nonneg : 0 ≤ 2 / (σ : ℝ) := by
    exact div_nonneg (by norm_num) (le_of_lt σ.2)
  exact
    hsqdist.trans <|
      mul_le_mul_of_nonneg_left hgap hfactor_nonneg

/-- For cyclic dual block proximal gradient, the sampled dual gap and the squared distance
to every primal minimizer satisfy the corresponding rate bounds at every outer iteration `k ≥ 2`. -/
theorem cyclic_dbpg_rate_bounds
    (k : ℕ) (hk : 2 ≤ k) :
    (q_opt(f, g) - q(f, g) (y (p * k)).ofLp).toReal ≤
        cyclicGapBound p σ R (q_opt(f, g) - q(f, g) y0.ofLp).toReal k ∧
      ∀ xStar : E,
        xStar ∈ unconstrained_problem_solutions
            (f + finite_sum_objective g) →
          ‖x (p * k) - xStar‖ ^ 2 ≤
            (2 / (σ : ℝ)) *
              cyclicGapBound p σ R (q_opt(f, g) - q(f, g) y0.ofLp).toReal k := by
  constructor
  · -- Part (a) is the dual-gap estimate already proved above.
    exact
      cyclic_dual_gap_le_max_geometric_or_sublinear
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        k
        hk
  · intro xStar h_xStar
    -- Part (b) is the companion primal-distance estimate for each minimizer.
    exact
      cyclic_primal_sqdist_le_max_geometric_or_sublinear
        (σ := σ)
        (f := f)
        (g := g)
        (y0 := y0)
        (x := x)
        (y := y)
        (h_problem := h_problem)
        (h_trajectory := h_trajectory)
        (α0 := α0)
        (h_initial_level := h_initial_level)
        (R := R)
        (h_R := h_R)
        xStar
        h_xStar
        k
        hk

end
