/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Cyclic
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDescent
import ReasLib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.Convex.Subdifferential.Scaling
import ReasLib.Analysis.SpecificLimits.QuadraticRecurrence
import ReasLib.Optimization.Proximal.Optimality
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Abel

/-!
# Objective rates for cyclic block proximal gradient

For a convex block composite objective, the block optimality conditions bound the
objective gap after a sweep by the norm of the residual at the final point times the
distance to the optimal set. On a bounded initial sublevel, this estimate and sufficient
decrease give a scalar recurrence controlled by the square of the next gap.

The resulting bound is the maximum of a geometrically decaying term and a term of
order `1 / k`. The module also gives an iteration bound for a prescribed accuracy.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 11.
-/

@[expose] public section

noncomputable section

universe v

open Metric
open scoped BigOperators ENNReal

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, CompleteSpace (Ei i)] [∀ i, ProperSpace (Ei i)]
variable [Nonempty (Fin p)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

variable
  (hconvex : CyclicBlockProximalGradientConvexAssumptions
    f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

/-- The real objective gap of a cyclic block proximal-gradient iterate is the composite
objective value at that iterate minus the optimal value. -/
def CBPG.objectiveGap (k : ℕ) : ℝ :=
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  ((f + separableSum g) (outer k)).toReal - FOpt

/-- A radius bounds the initial sublevel if every point with objective value at most
the initial value is within that distance of the optimizer set in the Euclidean product metric. -/
def CBPG.InitialSublevelRadius (Rα : PosReal) : Prop :=
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  let F := f + separableSum g
  let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
  ∀ ⦃x⦄, F x ≤ F (outer 0) → infDist (toPiLp x) (toPiLp '' XStar) ≤ Rα

include hconvex x0

/-- The CBPG objective gap sequence is nonnegative. -/
lemma cbpg_objective_gap_nonneg
    (k : ℕ) :
    0 ≤ (CBPG.objectiveGap hconvex x0 k) := by
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  let F := f + separableSum g
  have hlower : (FOpt : EReal) ≤ F (outer k) :=
    hproblem.optimal_value_isGLB.1 ⟨(outer k), rfl⟩
  have hreal : FOpt ≤ (F (outer k)).toReal :=
    EReal.toReal_le_toReal
      hlower
      (by simp)
      (cbpg_objective_value_ne_top hproblem x0 k)
  -- The real-valued gap is the finite objective value minus the optimal lower bound.
  exact sub_nonneg.mpr hreal

/-- Every optimizer in `XStar` attains the optimal objective value
`FOpt`. -/
lemma cbpg_objective_eq_optimal_value_of_mem_optimal_set
    {xStar : (i : Fin p) → Ei i}
    (hxStar : xStar ∈ XStar) :
    let F := f + separableSum g
    F xStar = (FOpt : EReal) := by
  intro F
  let hproblem := hconvex.toBlockProximalGradientAssumptions

  apply le_antisymm
  · exact hproblem.optimal_value_isGLB.2 <| by
      rintro _ ⟨y, rfl⟩
      have hxOpt : xStar ∈ unconstrained_problem_solutions F := by
        change xStar ∈ unconstrained_problem_solutions (f + separableSum g)
        rw [← hproblem.optimal_set_eq]
        exact hxStar
      exact (mem_unconstrained_problem_solutions_iff_forall_le.mp hxOpt) y
  · exact hproblem.optimal_value_isGLB.1 ⟨xStar, rfl⟩

/-- Every optimizer has finite separable penalty value, hence belongs to
the effective domain of `separableSum g`. -/
lemma cbpg_mem_effective_domain_of_mem_optimal_set
    {xStar : (i : Fin p) → Ei i}
    (hxStar : xStar ∈ XStar) :
    xStar ∈ effective_domain (separableSum g) := by
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let F := f + separableSum g
  have hFxStar :
      F xStar = (FOpt : EReal) :=
    cbpg_objective_eq_optimal_value_of_mem_optimal_set
      (hconvex := hconvex)
      (x0 := x0)
      hxStar
  have hg_ne_top :
      separableSum g xStar ≠ ⊤ := by
    -- If the separable penalty were `⊤`, then the composite objective would also be `⊤`,
    -- contradicting the finite optimizer value.
    intro hg_top
    have htop : F xStar = ⊤ := by
      calc
        F xStar = f xStar + separableSum g xStar := rfl
        _ = f xStar + ⊤ := by rw [hg_top]
        _ = ⊤ := EReal.add_top_of_ne_bot (hproblem.toIsBlockProximalGradientProblem.f_ne_bot xStar)
    rw [htop] at hFxStar
    exact EReal.coe_ne_top FOpt hFxStar.symm
  -- The optimizer value is finite from above, so it lies in the effective domain of `∑ g_i`.
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hg_ne_top)

/-- The final residual tuple at outer step `k`, formed by transporting
the stagewise prox residuals to the final point `x^{k+1}`. -/
abbrev cbpg_final_residual
    (k : ℕ) : (i : Fin p) → Ei i :=
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
  fun j ↦
    block_gradient j (outer (k + 1)) - block_gradient j (stage k j.1) +
      (hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1))

/-- At every feasible point, the composite objective equals the
coercion of the real sum of the smooth term and the blockwise penalty values. -/
lemma cbpg_objective_eq_real_sum_of_mem_effective_domain
    {xPoint : (i : Fin p) → Ei i}
    (hxPoint : xPoint ∈ effective_domain (separableSum g)) :
    let F := f + separableSum g
    F xPoint =
      ((((f xPoint).toReal + (∑ j, (g j (xPoint j)).toReal) : ℝ)) : EReal) := by
  intro F
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  have hxf :
      xPoint ∈ effective_domain f := by
    -- Feasibility for the block-separable penalty places the point in the effective domain of `f`.
    exact
      interior_subset
        (IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
          hproblem.toIsBlockProximalGradientProblem hxPoint)
  have hfx_val :
      f xPoint = ((((f xPoint).toReal : ℝ)) : EReal) := by
    -- The smooth term is finite on that effective domain, so it can be rewritten through `toReal`.
    exact
      (EReal.coe_toReal
        (mem_effective_domain.mp hxf).ne
        (hproblem.toIsBlockProximalGradientProblem.f_ne_bot xPoint)).symm

  change f xPoint + separableSum g xPoint = _
  rw [hfx_val,
    IsBlockProximalGradientProblem.separableSumEqCoeToRealSum
      hproblem.toIsBlockProximalGradientProblem
      hxPoint]
  simp [EReal.coe_add]

/-- The final residual coordinate splits into the stage residual plus the
smooth-gradient drift from the stage point to the outer successor. -/
lemma cbpg_final_residual_coordinate_eq_stage_residual_plus_drift
    (k : ℕ) (j : Fin p) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j =
      (hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1)) +
        (block_gradient j (outer (k + 1)) - block_gradient j (stage k j.1)) := by
  intro hproblem outer stage
  -- Expand the residual definition and regroup the stage term with the smooth-gradient drift.
  dsimp only [cbpg_final_residual, hproblem, outer, stage]
  abel

/-- Each final residual coordinate is bounded by the full outer-step norm
with the coefficient `L_f + L_max`. -/
lemma cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step
    (k : ℕ) (j : Fin p) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let x₂ := fun k : ℕ ↦ toPiLp (outer k)
    ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ≤
      ((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) * ‖(x₂ k) - (x₂ (k + 1))‖ := by
  intro hproblem outer toPiLp x₂
  let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
  have hxkp1_g :
      outer (k + 1) ∈ effective_domain (separableSum g) := by
    simpa only [outer, cyclic_block_proximal_gradient_inner_iterate_zero] using
      cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 (k + 1) 0 (Nat.zero_le p)
  have hxkp1_int :
      (outer (k + 1)) ∈ interior (effective_domain f) :=
    IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
      hproblem.toIsBlockProximalGradientProblem hxkp1_g
  have hxstage_g :
      (stage k j.1) ∈ effective_domain (separableSum g) :=
    cbpg_auxiliary_iterate_mem_effective_domain hproblem x0
      k
      j.1
      (Nat.le_of_lt j.2)
  have hxstage_int :
      (stage k j.1) ∈ interior (effective_domain f) :=
    IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
      hproblem.toIsBlockProximalGradientProblem hxstage_g
  have hdrift_base :
      ‖block_gradient j (outer (k + 1)) - block_gradient j (stage k j.1)‖ ≤
        (Lf : ℝ) *
          ‖toPiLp (outer (k + 1)) -
            toPiLp (stage k j.1)‖ :=
    cbpg_block_gradient_difference_le_lf_mul_toPiLp_norm
      hproblem
      j
      (outer (k + 1))
      (stage k j.1)
      hxkp1_int
      hxstage_int
  have hdrift :
      ‖block_gradient j (outer (k + 1)) - block_gradient j (stage k j.1)‖ ≤
        (Lf : ℝ) * ‖(x₂ k) - (x₂ (k + 1))‖ := by
    have hsuffix :
        ‖toPiLp (stage k j.1) - toPiLp (outer (k + 1))‖ ≤ ‖x₂ k - x₂ (k + 1)‖ :=
      cbpg_suffix_displacement_toPiLp_norm_le_outer_step hproblem x0 k j
    have hLf_nonneg : 0 ≤ (Lf : ℝ) := by
      exact_mod_cast Lf.2
    have hsuffix' :
        ‖toPiLp (outer (k + 1)) - toPiLp (stage k j.1)‖ ≤ ‖x₂ k - x₂ (k + 1)‖ :=
      (norm_sub_rev _ _).le.trans hsuffix
    exact hdrift_base.trans <| mul_le_mul_of_nonneg_left hsuffix' hLf_nonneg
  have hbefore_eq :
      (stage k j.1) j = (outer k) j := by
    exact
      cbpg_auxiliary_iterate_apply_eq_outer_iterate
        hproblem
        x0
        k
        j.1
        j
        (le_rfl)
  have hafter_eq :
      (stage k (j.1 + 1)) j = (outer (k + 1)) j :=
    cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k (j.1 + 1) j
        (Nat.lt_succ_self _) j.2
  have hsucc :
      (stage k (j.1 + 1)) =
        block_coordinate_update
          (stage k j.1)
          j
          (hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) -
            (stage k j.1) j) := by
    -- The active block update is exactly the canonical prox step at stage `j`.
    simpa [block_coordinate_update] using
      cyclic_block_proximal_gradient_method_inner_succ hproblem (hproblem.interior_effective_domain_point x0) k j.2
  have hprox :
      hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) =
        (stage k (j.1 + 1)) j := by
    have hcoord := congrArg (fun z : (i : Fin p) → Ei i ↦ z j) hsucc
    simpa [block_coordinate_update] using hcoord.symm
  have hstage_coord :
      (hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1)) =
        (Li j : ℝ) • (outer k j - outer (k + 1) j) := by

    calc
      (hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1)) =
          (Li j : ℝ) •
            ((stage k j.1) j -
              hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1)) := by
        simpa using
          hproblem.toIsBlockProximalGradientProblem.gradient_mapping_def
            (Li j) (stage k j.1) j
      _ = (Li j : ℝ) • (stage k j.1 j - stage k (j.1 + 1) j) := by
        rw [hprox]
      _ = (Li j : ℝ) • (outer k j - outer (k + 1) j) := by
        rw [hbefore_eq, hafter_eq]
  have hLj_le_max :
      (Li j : ℝ) ≤ ((cbpg_max_block_stepsize Li : PosReal) : ℝ) := by
    rw [cbpg_max_block_stepsize_def]
    exact Finset.le_sup' (s := (Finset.univ : Finset (Fin p))) (f := Li) (Finset.mem_univ j)
  have hstage :
      ‖(hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1))‖ ≤
        ((cbpg_max_block_stepsize Li : PosReal) : ℝ) * ‖(x₂ k) - (x₂ (k + 1))‖ := by
    calc
      ‖(hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1))‖ =
          (Li j : ℝ) * ‖(outer k) j - (outer (k + 1)) j‖ := by
        rw [hstage_coord, norm_smul, Real.norm_of_nonneg (le_of_lt (Li j).2)]
      _ ≤ (Li j : ℝ) * ‖(x₂ k) - (x₂ (k + 1))‖ := by
        exact mul_le_mul_of_nonneg_left
          (by simpa [x₂, toPiLp] using PiLp.norm_apply_le (x₂ k - x₂ (k + 1)) j)
          (le_of_lt (PosReal.coe_pos (Li j)))
      _ ≤ ((cbpg_max_block_stepsize Li : PosReal) : ℝ) * ‖(x₂ k) - (x₂ (k + 1))‖ := by
        gcongr
  -- Combine the stage residual estimate with the smooth-gradient drift estimate.
  calc
    ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ≤
        ‖(hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j (stage k j.1))‖ +
          ‖block_gradient j (outer (k + 1)) - block_gradient j (stage k j.1)‖ := by
      rw [cbpg_final_residual_coordinate_eq_stage_residual_plus_drift
        (hconvex := hconvex) (x0 := x0) k j]
      exact norm_add_le _ _
    _ ≤
        ((cbpg_max_block_stepsize Li : PosReal) : ℝ) * ‖(x₂ k) - (x₂ (k + 1))‖ +
          (Lf : ℝ) * ‖(x₂ k) - (x₂ (k + 1))‖ := by
      exact add_le_add hstage hdrift
    _ =
        ((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) *
          ‖(x₂ k) - (x₂ (k + 1))‖ := by
      ring

/-- The stagewise prox optimality condition yields a public one-block
subgradient certificate for the final residual coordinate at `x^{k+1}`. -/
lemma cbpg_final_residual_coordinate_mem_euclideanSubdifferential
    (k : ℕ) (j : Fin p) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
        block_gradient j (outer (k + 1)) ∈
      euclideanSubdifferential (g j) (outer (k + 1) j) := by
  intro hproblem outer
  let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
  let M : PosReal := Li j
  let xStage : (i : Fin p) → Ei i := (stage k j.1)
  let xNext : Ei j := (stage k (j.1 + 1)) j
  have hxNext :
      xNext = hproblem.toIsBlockProximalGradientProblem.prox_point M j xStage := by
    have hsucc :
        (stage k (j.1 + 1)) =
          block_coordinate_update
            xStage
            j
            (hproblem.toIsBlockProximalGradientProblem.prox_point M j xStage - xStage j) := by
      -- The active-block auxiliary successor is exactly the owner one-block prox update.
      simpa [xStage, M, block_coordinate_update] using
        cyclic_block_proximal_gradient_method_inner_succ hproblem (hproblem.interior_effective_domain_point x0) k j.2
    -- Reading the active coordinate of that block update recovers the prox point itself.
    simpa [xNext, xStage, M, block_coordinate_update] using congrArg (fun z ↦ z j) hsucc
  have hprox_eq :
      prox (((1 / M : PosReal) : EReal) • g j)
          (xStage j - (1 / M : ℝ) • block_gradient j xStage) = {xNext} := by
    -- The one-block prox owner packages the updated block value as a singleton prox set.
    rw [hxNext]
    exact hproblem.toIsBlockProximalGradientProblem.prox_point_eq_singleton M j xStage
  have hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (g j)
      (hproblem.block_g_proper j)
      (hproblem.block_g_closed j)
      (hproblem.block_g_convex j)
      (1 / M)
  have hprox_sub :
      InnerProductSpace.toDualMap ℝ (Ei j)
          ((xStage j - (1 / M : ℝ) • block_gradient j xStage) - xNext) ∈
        strongDualSubdifferential ((((1 / M : PosReal) : EReal) • g j)) xNext := by
    -- Convert the prox singleton description into the standard owner subgradient certificate.
    exact
      (prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
        ((((1 / M : PosReal) : EReal) • g j))
        hscaled.1
        hscaled.2.2
        (xStage j - (1 / M : ℝ) • block_gradient j xStage)
        xNext).mp hprox_eq
  have hscaled_sub :
      (InnerProductSpace.toDualMap ℝ (Ei j)
          ((hproblem.toIsBlockProximalGradientProblem.gradient_mapping M j xStage) - block_gradient j xStage) :
            Module.Dual ℝ (Ei j)) ∈
        subdifferential (g j) xNext := by
    have hM0 : (M : ℝ) ≠ 0 := ne_of_gt (PosReal.coe_pos M)
    let v : Ei j :=
      (hproblem.toIsBlockProximalGradientProblem.gradient_mapping M j xStage) -
        block_gradient j xStage
    have hvec :
        (xStage j - (1 / M : ℝ) • block_gradient j xStage) - xNext =
          (1 / M : ℝ) • v := by
      dsimp [v]
      rw [hxNext]
      simp [smul_sub, smul_smul, one_div, hM0, sub_eq_add_neg]
      abel
    have hsub_scaled :
        (InnerProductSpace.toDualMap ℝ (Ei j) ((1 / M : ℝ) • v) :
            Module.Dual ℝ (Ei j)) ∈
          subdifferential ((((1 / M : PosReal) : EReal) • g j)) xNext := by
      rw [mem_strongDualSubdifferential] at hprox_sub
      rw [← hvec]
      exact hprox_sub
    have htransport :=
      (mem_subdifferential_pos_real_mul_iff
        (g j)
        (1 / M : ℝ)
        (one_div_pos.mpr (PosReal.coe_pos M))
        xNext
        (InnerProductSpace.toDualMap ℝ (Ei j) ((1 / M : ℝ) • v))).mp hsub_scaled
    simpa [v, smul_smul, one_div, hM0, inv_mul_cancel₀] using htransport
  have hstage_mem :
      (hproblem.toIsBlockProximalGradientProblem.gradient_mapping M j xStage) - block_gradient j xStage ∈
        euclideanSubdifferential (g j) xNext := by
    -- Pass from the owner dual subgradient to the Euclidean/vector-side subgradient.
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hscaled_sub
  have hresidual_eq :
      cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j - block_gradient j (outer (k + 1)) =
        (hproblem.toIsBlockProximalGradientProblem.gradient_mapping M j xStage) - block_gradient j xStage := by
    -- After subtracting the final smooth gradient, only the stagewise prox residual remains.
    dsimp only [cbpg_final_residual, M, xStage, stage, outer, hproblem]
    abel
  have hpoint :
      xNext = (outer (k + 1)) j := by
    -- The updated coordinate persists until the end of the full outer cycle.
    simpa [xNext] using
      cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k (j.1 + 1) j
        (Nat.lt_succ_self _) j.2
  -- Rewrite both the base point and the residual vector into the final-iterate formulation.
  simpa [hresidual_eq, hpoint] using hstage_mem

/-- Convexity of the smooth term bounds its block-gradient support sum at any interior point. -/
lemma cbpg_convex_support_sum_at_point
    {xPoint xStar : (i : Fin p) → Ei i}
    (hxPoint : xPoint ∈ interior (effective_domain f))
    (hxStar : xStar ∈ effective_domain f) :
    ∑ i, inner ℝ (block_gradient i xPoint) (xStar i - xPoint i) ≤
      (f xStar).toReal - (f xPoint).toReal := by
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  have hdiffAt :
      DifferentiableAt ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xPoint := by
    exact
      (hproblem.f_toReal_differentiableOn_interior_effective_domain xPoint hxPoint).differentiableAt
        (isOpen_interior.mem_nhds hxPoint)
  have hconv :
      ConvexOn ℝ (effective_domain f) (fun y ↦ (f y).toReal) :=
    convexOn_toReal_of_is_convex_function
      hconvex.f_convex
      (fun y _ ↦ hproblem.toIsBlockProximalGradientProblem.f_ne_bot y)
  let line : ℝ →ᵃ[ℝ] ((i : Fin p) → Ei i) := AffineMap.lineMap xPoint xStar
  let φ : ℝ → ℝ := fun t ↦ (f (line t)).toReal
  have hφ_convex : ConvexOn ℝ (line ⁻¹' effective_domain f) φ := by
    simpa [φ, line] using! hconv.comp_affineMap line
  have hφ_zero : (0 : ℝ) ∈ line ⁻¹' effective_domain f := by
    simpa [line] using interior_subset hxPoint
  have hφ_one : (1 : ℝ) ∈ line ⁻¹' effective_domain f := by
    simpa [line] using hxStar
  have hφ_deriv :
      HasDerivAt φ
        ((fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xPoint)
          (xStar - xPoint)) 0 := by
    have hbase :
        HasFDerivAt
          (fun y : (i : Fin p) → Ei i ↦ (f y).toReal)
          (fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xPoint)
          (line 0) := by
      simpa [line] using hdiffAt.hasFDerivAt
    have hline : HasDerivAt line (xStar - xPoint) 0 := by
      simpa [line] using
        (show HasDerivAt (AffineMap.lineMap xPoint xStar) (xStar - xPoint) (0 : ℝ) from
          AffineMap.hasDerivAt_lineMap)
    simpa [φ, line] using! HasFDerivAt.comp_hasDerivAt (x := 0) hbase hline
  have hsecant :=
    hφ_convex.le_slope_of_hasDerivAt hφ_zero hφ_one zero_lt_one hφ_deriv
  have hsecant' :
      (fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xPoint)
          (xStar - xPoint) ≤
        (f xStar).toReal - (f xPoint).toReal := by
    simpa [φ, line, slope] using hsecant
  rw [cbpg_fderiv_apply_eq_sum_block_pairings hproblem hxPoint] at hsecant'
  exact hsecant'

/-- The objective gap at `x^{k+1}` is at most the Euclidean norm of the final residual
times the Euclidean distance from that iterate to any optimizer. -/
lemma cbpg_objective_gap_le_final_residual_mul_dist
    {xStar : (i : Fin p) → Ei i}
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let x₂ := fun k : ℕ ↦ toPiLp (outer k)
    (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
        dist (x₂ (k + 1)) (toPiLp xStar) := by
  intro hproblem outer toPiLp x₂
  let F := f + separableSum g
  have hxkp1_g :
      outer (k + 1) ∈ effective_domain (separableSum g) := by
    simpa only [outer, cyclic_block_proximal_gradient_inner_iterate_zero] using
      cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 (k + 1) 0 (Nat.zero_le p)
  have hxkp1_int :
      (outer (k + 1)) ∈ interior (effective_domain f) := by
    -- The final outer iterate stays in the smooth interior because its separable penalty is finite.
    exact
      IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
        hproblem.toIsBlockProximalGradientProblem hxkp1_g
  have hxkp1_f :
      (outer (k + 1)) ∈ effective_domain f := interior_subset hxkp1_int
  have hxStar_g :
      xStar ∈ effective_domain (separableSum g) :=
    cbpg_mem_effective_domain_of_mem_optimal_set
      (hconvex := hconvex)
      (x0 := x0)
      hxStar
  have hxStar_f :
      xStar ∈ effective_domain f := by
    -- Every optimizer is also feasible for the smooth term.
    exact
      interior_subset
        (IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
          hproblem.toIsBlockProximalGradientProblem hxStar_g)
  have hsupport :=
    cbpg_convex_support_sum_at_point
      (hconvex := hconvex) (x0 := x0) hxkp1_int hxStar_f
  have hsupport_f :
      (f (outer (k + 1))).toReal - (f xStar).toReal ≤
        ∑ i, inner ℝ (block_gradient i (outer (k + 1))) ((outer (k + 1)) i - xStar i) := by
    have hsum_neg :
        (∑ i, inner ℝ (block_gradient i (outer (k + 1))) ((outer (k + 1)) i - xStar i)) =
          -(∑ i, inner ℝ (block_gradient i (outer (k + 1))) (xStar i - (outer (k + 1)) i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← inner_neg_right]
      congr 1
      abel
    rw [hsum_neg]
    linarith [neg_le_neg hsupport]
  have hblock_gap :
      ∀ j : Fin p,
        (g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal ≤
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
              block_gradient j (outer (k + 1)))
            ((outer (k + 1)) j - xStar j) := by
    intro j
    have hxkp1j :
        (outer (k + 1)) j ∈ effective_domain (g j) := by
      exact
        block_mem_effective_domain_of_mem_separableSum_effective_domain
          g
          hproblem.block_g_proper
          hxkp1_g
          j
    have hxStarj :
        xStar j ∈ effective_domain (g j) := by
      exact
        block_mem_effective_domain_of_mem_separableSum_effective_domain
          g
          hproblem.block_g_proper
          hxStar_g
          j
    have hmem :
        cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
            block_gradient j (outer (k + 1)) ∈
          euclideanSubdifferential (g j) (outer (k + 1) j) :=
      cbpg_final_residual_coordinate_mem_euclideanSubdifferential
        (hconvex := hconvex)
        (x0 := x0)
        k
        j
    have hsub :
        (InnerProductSpace.toDualMap ℝ (Ei j)
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
              block_gradient j (outer (k + 1)))) (xStar j - (outer (k + 1)) j) ≤
          (g j (xStar j)).toReal - (g j (outer (k + 1) j)).toReal := by
      rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hmem
      exact
        subgradient_eval_le_toReal_sub
          (g j)
          (outer (k + 1) j)
          (xStar j)
          (fun z hz ↦ (hproblem.block_g_proper j).ne_bot z)
          hxkp1j
          hxStarj
          (by simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hmem)
    have hbase :
        (g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal ≤
          -inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
              block_gradient j (outer (k + 1)))
            (xStar j - (outer (k + 1)) j) := by
      calc
        (g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal =
            -((g j (xStar j)).toReal - (g j (outer (k + 1) j)).toReal) := by ring
        _ ≤
            -(InnerProductSpace.toDualMap ℝ (Ei j)
                (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
                  block_gradient j (outer (k + 1))))
                (xStar j - (outer (k + 1)) j) := neg_le_neg hsub
        _ =
            -inner ℝ
              (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
                block_gradient j (outer (k + 1)))
              (xStar j - (outer (k + 1)) j) := by
          rw [InnerProductSpace.toDualMap_apply_apply]
    calc
      (g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal ≤
          -inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
              block_gradient j (outer (k + 1)))
            (xStar j - (outer (k + 1)) j) := hbase
      _ = inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
              block_gradient j (outer (k + 1)))
            ((outer (k + 1)) j - xStar j) := by
        rw [← inner_neg_right]
        congr 1
        abel
  have hsupport_g :
      (∑ j, ((g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal)) ≤
        ∑ j,
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
              block_gradient j (outer (k + 1)))
            ((outer (k + 1)) j - xStar j) := by
    -- Sum the blockwise subgradient inequalities over the whole coordinate family.
    exact Finset.sum_le_sum fun j _ ↦ hblock_gap j
  have hsum_residual :
      (∑ i, inner ℝ (block_gradient i (outer (k + 1))) ((outer (k + 1)) i - xStar i)) +
          (∑ j,
            inner ℝ
              (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
                block_gradient j (outer (k + 1)))
              ((outer (k + 1)) j - xStar j)) =
        ∑ j,
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j)
            ((outer (k + 1)) j - xStar j) := by
    -- The smooth-gradient contribution and the correction term recombine into the final residual.
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [inner_sub_left]
    ring
  have hxkp1_obj :
      F (outer (k + 1)) =
        ((((f (outer (k + 1))).toReal + (∑ j, (g j (outer (k + 1) j)).toReal) : ℝ)) : EReal) :=
    cbpg_objective_eq_real_sum_of_mem_effective_domain
      (hconvex := hconvex)
      (x0 := x0)
      hxkp1_g
  have hxStar_obj :
      F xStar =
        ((((f xStar).toReal + (∑ j, (g j (xStar j)).toReal) : ℝ)) : EReal) :=
    cbpg_objective_eq_real_sum_of_mem_effective_domain
      (hconvex := hconvex)
      (x0 := x0)
      hxStar_g
  have hsum_xkp1 :
      (F (outer (k + 1))).toReal =
        (f (outer (k + 1))).toReal + ∑ j, (g j (outer (k + 1) j)).toReal := by
    simpa using! congrArg EReal.toReal hxkp1_obj
  have hsum_xStar :
      (f xStar).toReal + ∑ j, (g j (xStar j)).toReal = FOpt := by
    have hFxStar :
        F xStar = (FOpt : EReal) :=
      cbpg_objective_eq_optimal_value_of_mem_optimal_set
        (hconvex := hconvex)
        (x0 := x0)
        hxStar
    have hreal :
        ((((f xStar).toReal + (∑ j, (g j (xStar j)).toReal) : ℝ)) : EReal) =
          (FOpt : EReal) := by
      calc
        ((((f xStar).toReal + (∑ j, (g j (xStar j)).toReal) : ℝ)) : EReal) =
            F xStar := by
          symm
          exact hxStar_obj
        _ = (FOpt : EReal) := hFxStar
    simpa using! congrArg EReal.toReal hreal
  have hgap_sum :
      (CBPG.objectiveGap hconvex x0 (k + 1)) =
        (f (outer (k + 1))).toReal - (f xStar).toReal +
          ∑ j, ((g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal) := by
    -- Rewrite the objective gap through the real smooth term and the real blockwise penalty sum.
    calc
      (CBPG.objectiveGap hconvex x0 (k + 1)) = (F (outer (k + 1))).toReal - FOpt := by rfl
      _ = (F (outer (k + 1))).toReal -
            ((f xStar).toReal + ∑ j, (g j (xStar j)).toReal) := by
          rw [hsum_xStar]
      _ =
          ((f (outer (k + 1))).toReal + ∑ j, (g j (outer (k + 1) j)).toReal) -
            ((f xStar).toReal + ∑ j, (g j (xStar j)).toReal) := by
          rw [hsum_xkp1]
      _ =
          (f (outer (k + 1))).toReal - (f xStar).toReal +
            ∑ j, ((g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal) := by
          rw [Finset.sum_sub_distrib]
          ring
  have hsum_gap :
      (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
        ∑ j,
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j)
            ((outer (k + 1)) j - xStar j) := by
    -- Combine the smooth convex support inequality and the blockwise penalty inequalities.
    rw [hgap_sum]
    have hpair :
        (f (outer (k + 1))).toReal - (f xStar).toReal +
            ∑ j, ((g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal) ≤
          (∑ i, inner ℝ (block_gradient i (outer (k + 1))) ((outer (k + 1)) i - xStar i)) +
            (∑ j,
              inner ℝ
                (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
                  block_gradient j (outer (k + 1)))
                ((outer (k + 1)) j - xStar j)) := by
      linarith [hsupport_f, hsupport_g]
    calc
      (f (outer (k + 1))).toReal - (f xStar).toReal +
          ∑ j, ((g j (outer (k + 1) j)).toReal - (g j (xStar j)).toReal) ≤
        (∑ i, inner ℝ (block_gradient i (outer (k + 1))) ((outer (k + 1)) i - xStar i)) +
          (∑ j,
            inner ℝ
              (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j -
                block_gradient j (outer (k + 1)))
              ((outer (k + 1)) j - xStar j)) := hpair
      _ =
        ∑ j,
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j)
            ((outer (k + 1)) j - xStar j) := hsum_residual
  have hinner_residual :
      ∑ j,
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j)
            ((outer (k + 1)) j - xStar j) =
        inner ℝ
          (toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k))
          (toPiLp ((outer (k + 1)) - xStar)) := by
    -- Expand the canonical `PiLp` inner product coordinatewise.
    symm
    rw [PiLp.inner_apply]
    rfl
  have hcs :
      inner ℝ
          (toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k))
          (toPiLp ((outer (k + 1)) - xStar)) ≤
        ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
          ‖toPiLp ((outer (k + 1)) - xStar)‖ := by
    -- Apply Cauchy-Schwarz in the canonical Hilbert-product owner.
    exact
      real_inner_le_norm
        (toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k))
        (toPiLp ((outer (k + 1)) - xStar))
  have hnorm_dist :
      ‖toPiLp ((outer (k + 1)) - xStar)‖ =
        dist (x₂ (k + 1)) (toPiLp xStar) := by
    simp [dist_eq_norm, x₂, toPiLp]
  calc
    (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
        ∑ j,
          inner ℝ
            (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j)
            ((outer (k + 1)) j - xStar j) := hsum_gap
    _ =
        inner ℝ
          (toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k))
          (toPiLp ((outer (k + 1)) - xStar)) := hinner_residual
    _ ≤
        ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
          ‖toPiLp ((outer (k + 1)) - xStar)‖ := hcs
    _ =
        ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
          dist (x₂ (k + 1)) (toPiLp xStar) := by
      rw [hnorm_dist]

/-- Passing from a fixed optimizer to the optimal set upgrades the
pointwise residual-gap estimate to the distance to the optimizer set. -/
lemma cbpg_objective_gap_le_final_residual_mul_infDist
    (k : ℕ) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let x₂ := fun k : ℕ ↦ toPiLp (outer k)
    let XStar₂ := toPiLp '' XStar
    (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
        infDist (x₂ (k + 1)) XStar₂ := by
  intro hproblem outer toPiLp x₂ XStar₂
  by_cases hzero :
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ = 0
  · rcases hconvex.optimal_set_nonempty with ⟨xStar, hxStar⟩
    have hgap_zero :
        (CBPG.objectiveGap hconvex x0 (k + 1)) ≤ 0 := by
      -- If the residual norm vanishes, the fixed-optimizer estimate collapses the gap to zero.
      have hgap :
          CBPG.objectiveGap hconvex x0 (k + 1) ≤
            ‖toPiLp (cbpg_final_residual hconvex x0 k)‖ * dist (x₂ (k + 1)) (toPiLp xStar) :=
        cbpg_objective_gap_le_final_residual_mul_dist hconvex x0 hxStar k
      rw [hzero, zero_mul] at hgap
      exact hgap
    rw [hzero, zero_mul]
    exact hgap_zero
  · have hnorm_pos :
        0 < ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ := by
      have hne :
          0 ≠ ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ := by
        intro hnorm
        exact hzero hnorm.symm
      exact lt_of_le_of_ne (norm_nonneg _) hne
    have hscaled_le_dist :
        ∀ {xStar : (i : Fin p) → Ei i}, xStar ∈ XStar →
          (CBPG.objectiveGap hconvex x0 (k + 1)) /
              ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ≤
            dist (x₂ (k + 1)) (toPiLp xStar) := by
      intro xStar hxStar
      -- Divide the pointwise optimizer estimate by the positive residual norm.
      have hgap :
          CBPG.objectiveGap hconvex x0 (k + 1) ≤
            ‖toPiLp (cbpg_final_residual hconvex x0 k)‖ * dist (x₂ (k + 1)) (toPiLp xStar) :=
        cbpg_objective_gap_le_final_residual_mul_dist hconvex x0 hxStar k
      exact (div_le_iff₀ hnorm_pos).2 <| by simpa only [mul_comm] using hgap
    have hscaled_le_infDist :
        (CBPG.objectiveGap hconvex x0 (k + 1)) /
            ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ≤
          infDist (x₂ (k + 1)) XStar₂ := by
      -- The divided estimate holds against every optimizer, so it holds against the infimum
      -- distance to the optimal set.
      have hXStar₂ : (XStar₂).Nonempty :=
        hconvex.optimal_set_nonempty.image toPiLp
      exact (Metric.le_infDist hXStar₂).2 <| by
        intro xStar₂ hxStar₂
        rcases hxStar₂ with ⟨xStar, hxStar, rfl⟩
        exact hscaled_le_dist hxStar
    have hmul :
        ((CBPG.objectiveGap hconvex x0 (k + 1)) /
            ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖) *
            ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ≤
          infDist (x₂ (k + 1)) XStar₂ *
            ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ := by
      exact mul_le_mul_of_nonneg_right hscaled_le_infDist (norm_nonneg _)
    calc
      (CBPG.objectiveGap hconvex x0 (k + 1)) =
          ((CBPG.objectiveGap hconvex x0 (k + 1)) /
              ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖) *
            ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ := by
        field_simp [hzero]
      _ ≤ infDist (x₂ (k + 1)) XStar₂ *
            ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ := hmul
      _ = ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
            infDist (x₂ (k + 1)) XStar₂ := by ring

/-- The squared Euclidean norm of the final residual is at most
`p (L_f + L_max)^2` times the squared Euclidean norm of the full outer step. -/
lemma cbpg_final_residual_norm_sq_le_outer_step
    (k : ℕ) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let x₂ := fun k : ℕ ↦ toPiLp (outer k)
    ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) ≤
      (p : ℝ) *
        (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
        ‖(x₂ k) - (x₂ (k + 1))‖ ^ (2 : ℕ) := by
  intro hproblem outer toPiLp x₂
  let C : ℝ := (Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)
  let s : ℝ := ‖(x₂ k) - (x₂ (k + 1))‖
  have hpilp_sq :
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) =
        Finset.sum Finset.univ
          (fun j : Fin p ↦ ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ^ (2 : ℕ)) := by
    -- Expand the canonical `L²` norm of the residual tuple as the sum of the squared coordinates.
    simpa [toPiLp] using
      (PiLp.norm_sq_eq_of_L2
        (fun j : Fin p ↦ Ei j)
        (toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)))
  have hcoord_sq :
      ∀ j : Fin p,
        ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ^ (2 : ℕ) ≤
          (C * s) ^ (2 : ℕ) := by
    intro j
    exact
      pow_le_pow_left₀
        (norm_nonneg _)
        (cbpg_final_residual_coordinate_norm_le_lf_plus_lmax_mul_outer_step
          (hconvex := hconvex)
          (x0 := x0)
          k
          j)
        2
  have hsum :
      Finset.sum Finset.univ
          (fun j : Fin p ↦ ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ^ (2 : ℕ)) ≤
        Finset.sum Finset.univ (fun _ : Fin p ↦ (C * s) ^ (2 : ℕ)) := by
    -- Sum the uniform coordinatewise residual bound over all blocks.
    exact Finset.sum_le_sum fun j _ ↦ hcoord_sq j
  -- Finish by transporting to `PiLp`, summing the coordinate bounds, and expanding the constant.
  calc
    ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) =
        Finset.sum Finset.univ
          (fun j : Fin p ↦ ‖cbpg_final_residual (hconvex := hconvex) (x0 := x0) k j‖ ^ (2 : ℕ)) := by
      exact hpilp_sq
    _ ≤ Finset.sum Finset.univ (fun _ : Fin p ↦ (C * s) ^ (2 : ℕ)) := hsum
    _ = (p : ℝ) * (C * s) ^ (2 : ℕ) := by
      simp [Finset.card_univ, C, s, mul_assoc, mul_left_comm, mul_comm]
    _ = (p : ℝ) * (C ^ (2 : ℕ)) * (s ^ (2 : ℕ)) := by
      rw [pow_two, pow_two]
      ring
    _ =
        (p : ℝ) *
          (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
          ‖(x₂ k) - (x₂ (k + 1))‖ ^ (2 : ℕ) := by
      rfl

/-- A radius bound for the initial sublevel controls the squared objective gap at the
next iterate by `p (L_f + L_max)^2 R_α^2` times the squared Euclidean step norm. -/
lemma cbpg_objective_gap_sq_bound_of_radius_bound
    (Rα : PosReal)
    (hRα : CBPG.InitialSublevelRadius hconvex x0 Rα)
    (k : ℕ) :
    let hproblem := hconvex.toBlockProximalGradientAssumptions
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let x₂ := fun k : ℕ ↦ toPiLp (outer k)
    cbpgObjectiveGapSqBound Lf Li Rα
      (fun z : PiLp 2 Ei ↦ F z) x₂ FOpt k := by
  intro hproblem outer F toPiLp x₂
  let XStar₂ := toPiLp '' XStar
  have hanti :
      Antitone (fun n ↦ F (outer n)) :=
    cbpg_objective_values_antitone hproblem x0
  have hxk_le_x0 :
      F (outer (k + 1)) ≤ F (outer 0) := by
    -- The full outer sequence stays in the initial sublevel set because the objective is
    -- antitone along CBPG iterates.
    simpa using hanti (Nat.zero_le (k + 1))
  have hinfDist_le :
      infDist (x₂ (k + 1)) XStar₂ ≤ Rα :=
    hRα hxk_le_x0
  have hgap_inf :
      (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
        ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
          infDist (x₂ (k + 1)) XStar₂ :=
    cbpg_objective_gap_le_final_residual_mul_infDist
      (hconvex := hconvex)
      (x0 := x0)
      k
  have hgap_radius :
      (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
        ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ * (Rα : ℝ) := by
    -- The radius bound upgrades the `infDist` term to the textbook radius `R_α`.
    calc
      (CBPG.objectiveGap hconvex x0 (k + 1)) ≤
          ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ *
            infDist (x₂ (k + 1)) XStar₂ := hgap_inf
      _ ≤ ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ * (Rα : ℝ) := by
        exact mul_le_mul_of_nonneg_left hinfDist_le (norm_nonneg _)
  have hgap_nonneg :
      0 ≤ (CBPG.objectiveGap hconvex x0 (k + 1)) :=
    cbpg_objective_gap_nonneg
      (hconvex := hconvex)
      (x0 := x0)
      (k + 1)
  have hresidual_nonneg :
      0 ≤ ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ :=
    norm_nonneg _
  have hgap_sq :
      (CBPG.objectiveGap hconvex x0 (k + 1)) ^ (2 : ℕ) ≤
        ((Rα : ℝ) ^ (2 : ℕ)) *
          ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) := by
    -- Squaring the radius estimate is valid because all factors are nonnegative.
    nlinarith [hgap_radius, hgap_nonneg, hresidual_nonneg, PosReal.coe_pos Rα]
  have hresidual_sq :
      ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) ≤
        (p : ℝ) *
          (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
          ‖(x₂ k) - (x₂ (k + 1))‖ ^ (2 : ℕ) :=
    cbpg_final_residual_norm_sq_le_outer_step
      (hconvex := hconvex)
      (x0 := x0)
      k
  have hR_sq_nonneg : 0 ≤ ((Rα : ℝ) ^ (2 : ℕ)) := by
    positivity
  have hscaled :
      ((Rα : ℝ) ^ (2 : ℕ)) *
          ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) ≤
        ((Rα : ℝ) ^ (2 : ℕ)) *
          ((p : ℝ) *
            (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
            ‖(x₂ k) - (x₂ (k + 1))‖ ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hresidual_sq hR_sq_nonneg

  calc
    ((F (outer (k + 1))).toReal - FOpt) ^ (2 : ℕ) = (CBPG.objectiveGap hconvex x0 (k + 1)) ^ (2 : ℕ) := by
      rfl
    _ ≤
        ((Rα : ℝ) ^ (2 : ℕ)) *
          ‖toPiLp (cbpg_final_residual (hconvex := hconvex) (x0 := x0) k)‖ ^ (2 : ℕ) := hgap_sq
    _ ≤
        ((Rα : ℝ) ^ (2 : ℕ)) *
          ((p : ℝ) *
            (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
            ‖(x₂ k) - (x₂ (k + 1))‖ ^ (2 : ℕ)) := hscaled
    _ =
        (p : ℝ) *
          (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
          ((Rα : ℝ) ^ (2 : ℕ)) *
          ‖(x₂ k) - (x₂ (k + 1))‖ ^ (2 : ℕ) := by ring

/-- The one-step CBPG decrease estimate induces the scalar quadratic
recurrence for the objective-gap sequence. -/
lemma cbpg_objective_gap_step_recurrence
    (Rα : PosReal)
    (hRα : CBPG.InitialSublevelRadius hconvex x0 Rα)
    (k : ℕ) :
    CBPG.objectiveGap hconvex x0 k - (CBPG.objectiveGap hconvex x0 (k + 1)) ≥
      cbpg_quadratic_gap_constant Lf Li Rα * ((CBPG.objectiveGap hconvex x0 (k + 1)) ^ (2 : ℕ)) := by
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  let F := f + separableSum g
  let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
  let x₂ := fun k : ℕ ↦ toPiLp (outer k)
  have hgapSq :
      cbpgObjectiveGapSqBound Lf Li Rα
        (fun z : PiLp 2 Ei ↦ F z) x₂ FOpt k :=
    cbpg_objective_gap_sq_bound_of_radius_bound
      (hconvex := hconvex)
      (x0 := x0)
      Rα
      hRα
      k
  have hstep :
      cbpgStepDecreaseBound Li
        (fun z : PiLp 2 Ei ↦ F z) x₂ k :=
    cbpg_sufficient_decrease_outer_step hproblem x0 k
  have hdropE :
      F (outer k) - F (outer (k + 1)) ≥
        (((cbpg_quadratic_gap_constant Lf Li Rα *
            (((F (outer (k + 1))).toReal - FOpt) ^ (2 : ℕ)) : ℝ) : EReal)) := by
    exact
      cbpg_step_decrease_ge_sq_objective_gap (F := fun z : PiLp 2 Ei ↦ F z)
        (x := x₂) Rα k hgapSq hstep
  have hdrop_real :
      (F (outer k)).toReal - (F (outer (k + 1))).toReal ≥
        cbpg_quadratic_gap_constant Lf Li Rα *
          (((F (outer (k + 1))).toReal - FOpt) ^ (2 : ℕ)) := by
    -- Rewrite the finite objective drop into the real form before comparing coefficients.
    have hfiniteDrop :
        F (outer k) - F (outer (k + 1)) =
          (((F (outer k)).toReal - (F (outer (k + 1))).toReal : ℝ) : EReal) :=
      cbpg_objective_gap_eq_coe_toReal_sub hproblem x0 k
    rw [hfiniteDrop] at hdropE
    exact EReal.coe_le_coe_iff.mp hdropE
  change (F (outer k)).toReal - FOpt - ((F (outer (k + 1))).toReal - FOpt) ≥ _
  rw [sub_sub_sub_cancel_right]
  exact hdrop_real

/-- The convex CBPG assumptions supply a radius controlling the initial
sublevel set in the Euclidean distance to the optimizer set. -/
lemma cbpg_exists_initial_sublevel_radius :
    ∃ Rα : PosReal, CBPG.InitialSublevelRadius hconvex x0 Rα := by
  let hproblem := hconvex.toBlockProximalGradientAssumptions
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  let F := f + separableSum g
  let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
  let XStar₂ := toPiLp '' XStar
  let α0 : PosReal :=
    ⟨max (F (outer 0)).toReal 0 + 1,
      add_pos_of_nonneg_of_pos (le_max_right (F (outer 0)).toReal 0) zero_lt_one⟩
  have hα0 :
      F (outer 0) ≤ (((α0 : ℝ)) : EReal) := by
    have htop := cbpg_objective_value_ne_top hproblem x0 0
    have hbot := cbpg_objective_value_ne_bot hproblem x0 0
    -- Compare the finite initial objective value with the positive level `α0`.
    calc
      F (outer 0) = ((((F (outer 0)).toReal : ℝ)) : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      _ ≤ (((α0 : ℝ)) : EReal) := by
        refine EReal.coe_le_coe ?_
        have hmax : (F (outer 0)).toReal ≤ max (F (outer 0)).toReal 0 := le_max_left _ _
        change (F (outer 0)).toReal ≤ max (F (outer 0)).toReal 0 + 1
        exact hmax.trans (by linarith)
  obtain ⟨Rraw, hRraw⟩ :=
    hconvex.bounded_sublevel_distance_to_each_optimal_point α0
  obtain ⟨i⟩ := ‹Nonempty (Fin p)›
  have hp_pos : 0 < (p : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  let c : PosReal := ⟨Real.sqrt (p : ℝ), Real.sqrt_pos.2 hp_pos⟩
  let Rα : PosReal :=
    ⟨(c : ℝ) * (Rraw : ℝ), mul_pos (PosReal.coe_pos c) (PosReal.coe_pos Rraw)⟩
  rcases hconvex.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine ⟨Rα, ?_⟩
  change ∀ ⦃x⦄, F x ≤ F (outer 0) → infDist (toPiLp x) XStar₂ ≤ Rα
  intro xPoint hxPoint
  have hraw : ‖xPoint - xStar‖ ≤ (Rraw : ℝ) :=
    hRraw (hxPoint.trans hα0) hxStar
  refine (infDist_le_dist_of_mem (show toPiLp xStar ∈ XStar₂ from ⟨xStar, hxStar, rfl⟩)).trans ?_
  calc
    dist (toPiLp xPoint) (toPiLp xStar) = ‖toPiLp (xPoint - xStar)‖ := by
      simp [dist_eq_norm]
    _ ≤ Real.sqrt (p : ℝ) * ‖xPoint - xStar‖ :=
      by
      simpa only [toPiLp, PiLp.coe_symm_continuousLinearEquiv, Fintype.card_fin] using
        PiLp.norm_toLp_two_le_sqrt_card_mul (xPoint - xStar)
    _ ≤ Real.sqrt (p : ℝ) * (Rraw : ℝ) := by
      exact mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg _)
    _ = (Rα : ℝ) := by rfl

/-- After setting the scalar recurrence parameter to the reciprocal of
the CBPG quadratic-gap coefficient, the sublinear term rewrites to the textbook
quantity `4 / (c t)`. -/
lemma cbpg_sublinear_term_eq
    (Rα : PosReal) (t : ℝ) :
    let γ : PosReal :=
      ⟨(cbpg_quadratic_gap_constant Lf Li Rα)⁻¹,
        inv_pos.mpr
          (cbpg_quadratic_gap_constant_pos (Lf := Lf) (Li := Li) Rα)⟩
    4 * (γ : ℝ) / t =
      4 / (cbpg_quadratic_gap_constant Lf Li Rα * t) := by
  dsimp
  by_cases ht : t = 0
  · -- When `t = 0`, both rational expressions are definitionally zero.
    simp [ht]
  · have hc_ne : cbpg_quadratic_gap_constant Lf Li Rα ≠ 0 :=
      (cbpg_quadratic_gap_constant_pos (Lf := Lf) (Li := Li) Rα).ne'
    -- For nonzero denominators, this is the textbook reciprocal identity.
    field_simp [hc_ne, ht]

/-- Packaging the quadratic recurrence with the reciprocal parameter
`γ` gives the scalar recurrence with coefficient `1 / γ`. -/
lemma cbpg_objective_gap_step_recurrence_with_gamma
    (Rα : PosReal)
    (hRα : CBPG.InitialSublevelRadius hconvex x0 Rα) :
    let γ : PosReal :=
      ⟨(cbpg_quadratic_gap_constant Lf Li Rα)⁻¹,
        inv_pos.mpr
          (cbpg_quadratic_gap_constant_pos (Lf := Lf) (Li := Li) Rα)⟩
    ∀ n : ℕ,
      CBPG.objectiveGap hconvex x0 n - (CBPG.objectiveGap hconvex x0 (n + 1)) ≥
        (1 / (γ : ℝ)) * ((CBPG.objectiveGap hconvex x0 (n + 1)) ^ (2 : ℕ)) := by
  intro γ n
  -- Inverting the reciprocal coefficient recovers the quadratic coefficient.
  simpa [γ, one_div] using
    cbpg_objective_gap_step_recurrence
      (hconvex := hconvex)
      (x0 := x0)
      Rα hRα n

/-- If a radius `R_α` bounds the distance from the initial sublevel set
`{x | F(x) ≤ F(x^0)}` to the optimal set `X^*`, then the objective gap at iteration `k ≥ 2`
is bounded by the maximum of the geometric term
`(1 / 2)^((k - 1) / 2) (F(x^0) - F_opt)` and the sublinear term
`8 p (L_f + L_max)^2 R_α^2 / (L_min (k - 1))`. -/
theorem CBPG.gap_le_max_of_radius
    (Rα : PosReal)
    (hRα : CBPG.InitialSublevelRadius hconvex x0 Rα)
    (k : ℕ) (hk : 2 ≤ k) :
    CBPG.objectiveGap hconvex x0 k ≤ (max
      (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * (CBPG.objectiveGap hconvex x0 0))
      (4 / (cbpg_quadratic_gap_constant Lf Li Rα * ((k - 1 : ℕ) : ℝ)))) := by
  let γ : PosReal :=
    ⟨(cbpg_quadratic_gap_constant Lf Li Rα)⁻¹,
      inv_pos.mpr
        (cbpg_quadratic_gap_constant_pos (Lf := Lf) (Li := Li) Rα)⟩
  have hstep :
      ∀ n : ℕ,
        CBPG.objectiveGap hconvex x0 n - (CBPG.objectiveGap hconvex x0 (n + 1)) ≥
          (1 / (γ : ℝ)) * ((CBPG.objectiveGap hconvex x0 (n + 1)) ^ (2 : ℕ)) := by

    simpa [γ] using
      cbpg_objective_gap_step_recurrence_with_gamma
        (hconvex := hconvex)
        (x0 := x0)
        Rα hRα
  have hmain :=
    QuadraticStepRecurrence.le_max_geometric_or_sublinear
      (a := fun n ↦ (CBPG.objectiveGap hconvex x0 n))
      (γ := (γ : ℝ)) (hγ := PosReal.coe_pos γ)
      (cbpg_objective_gap_nonneg (hconvex := hconvex) (x0 := x0))
      hstep
      hk
  have hcoeff :
      4 * (γ : ℝ) / (((k - 1 : ℕ) : ℝ)) =
        4 / (cbpg_quadratic_gap_constant Lf Li Rα * (((k - 1 : ℕ) : ℝ))) := by
    simpa [γ] using
      cbpg_sublinear_term_eq
        (hconvex := hconvex)
        (x0 := x0)
        (Rα := Rα)
        (t := (((k - 1 : ℕ) : ℝ)))

  calc
    CBPG.objectiveGap hconvex x0 k ≤
        max
          (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * (CBPG.objectiveGap hconvex x0 0))
          (4 * (γ : ℝ) / (((k - 1 : ℕ) : ℝ))) := hmain
    _ = (max
      (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * (CBPG.objectiveGap hconvex x0 0))
      (4 / (cbpg_quadratic_gap_constant Lf Li Rα * ((k - 1 : ℕ) : ℝ)))) := by
      rw [hcoeff]

/-- Under the convex cyclic block proximal-gradient assumptions, there exists a radius `R_α` together with
the corresponding initial-sublevel distance witness such that the CBPG objective gap at
iteration `k ≥ 2` is bounded by the maximum of the geometric and sublinear terms with that
`R_α`. -/
theorem cbpg_objective_gap_le_max_geometric_or_sublinear
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ Rα : PosReal,
      CBPG.InitialSublevelRadius hconvex x0 Rα ∧
      CBPG.objectiveGap hconvex x0 k ≤ (max
      (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) * (CBPG.objectiveGap hconvex x0 0))
      (4 / (cbpg_quadratic_gap_constant Lf Li Rα * ((k - 1 : ℕ) : ℝ)))) := by
  rcases cbpg_exists_initial_sublevel_radius
      (hconvex := hconvex) (x0 := x0) with ⟨Rα, hRα⟩
  refine ⟨Rα, hRα, ?_⟩

  exact
    CBPG.gap_le_max_of_radius
      (hconvex := hconvex)
      (x0 := x0)
      Rα hRα k hk

/-- If a radius `R_α` controls the initial sublevel set and the iteration index `n` satisfies the
logarithmic and reciprocal lower bounds for the tolerance `ε`, then the CBPG objective gap at step `n` is at most `ε`. -/
theorem CBPG.gap_le_of_iteration_bound
    (Rα : PosReal)
    (hRα : CBPG.InitialSublevelRadius hconvex x0 Rα)
    (ε : PosReal) (n : ℕ)
    (hn : (max
      ((2 / Real.log 2) * (Real.log ((CBPG.objectiveGap hconvex x0 0)) + Real.log (1 / (ε : ℝ))))
      (4 / (cbpg_quadratic_gap_constant Lf Li Rα * (ε : ℝ))) + 1) ≤ (n : ℝ)) :
    CBPG.objectiveGap hconvex x0 n ≤ ε := by
  let γ : PosReal :=
    ⟨(cbpg_quadratic_gap_constant Lf Li Rα)⁻¹,
      inv_pos.mpr
        (cbpg_quadratic_gap_constant_pos (Lf := Lf) (Li := Li) Rα)⟩
  have hstep :
      ∀ m : ℕ,
        CBPG.objectiveGap hconvex x0 m - (CBPG.objectiveGap hconvex x0 (m + 1)) ≥
          (1 / (γ : ℝ)) * ((CBPG.objectiveGap hconvex x0 (m + 1)) ^ (2 : ℕ)) := by

    simpa [γ] using
      cbpg_objective_gap_step_recurrence_with_gamma
        (hconvex := hconvex)
        (x0 := x0)
        Rα hRα
  have hcoeff :
      4 * (γ : ℝ) / (ε : ℝ) =
        4 / (cbpg_quadratic_gap_constant Lf Li Rα * (ε : ℝ)) := by
    simpa [γ] using
      cbpg_sublinear_term_eq
        (hconvex := hconvex)
        (x0 := x0)
        (Rα := Rα)
        (t := (ε : ℝ))
  have hn' :
      max
          ((2 / Real.log 2) * (Real.log ((CBPG.objectiveGap hconvex x0 0)) + Real.log (1 / (ε : ℝ))))
          (4 * (γ : ℝ) / (ε : ℝ)) +
        1 ≤
        (n : ℝ) := by
    rw [hcoeff]
    exact hn

  exact
    QuadraticStepRecurrence.le_epsilon_of_iteration_bound
      (a := fun m ↦ (CBPG.objectiveGap hconvex x0 m))
      (γ := (γ : ℝ)) (ε := (ε : ℝ))
      (PosReal.coe_pos γ) (PosReal.coe_pos ε)
      (cbpg_objective_gap_nonneg (hconvex := hconvex) (x0 := x0))
      hstep
      hn'

/-- Under the convex cyclic block proximal-gradient assumptions, there exists a radius `R_α` together with
the corresponding initial-sublevel distance witness such that, whenever the iteration index `n`
satisfies the textbook lower bound with that `R_α`, the objective gap at step `n` is at most
`ε`. -/
theorem cbpg_objective_gap_le_of_iteration_count_bound
    (ε : PosReal) (n : ℕ) :
    ∃ Rα : PosReal,
      CBPG.InitialSublevelRadius hconvex x0 Rα ∧
      ((max
      ((2 / Real.log 2) * (Real.log ((CBPG.objectiveGap hconvex x0 0)) + Real.log (1 / (ε : ℝ))))
      (4 / (cbpg_quadratic_gap_constant Lf Li Rα * (ε : ℝ))) + 1) ≤ (n : ℝ) →
        CBPG.objectiveGap hconvex x0 n ≤ ε) := by
  rcases cbpg_exists_initial_sublevel_radius
      (hconvex := hconvex) (x0 := x0) with ⟨Rα, hRα⟩
  refine ⟨Rα, hRα, ?_⟩
  intro hn

  exact
    CBPG.gap_le_of_iteration_bound
      (hconvex := hconvex)
      (x0 := x0)
      Rα hRα ε n hn
