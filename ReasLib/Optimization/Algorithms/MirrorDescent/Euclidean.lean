/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Optimization.Algorithms.MirrorDescent.Iteration
public import ReasLib.Optimization.Algorithms.MirrorDescent.RealIteration
public import ReasLib.Optimization.Proximal.Indicator
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Optimization.Algorithms.Subgradient.Projected
import ReasLib.Analysis.Optimization.Bregman.Quadratic

/-!
# Euclidean mirror descent

For the mirror potential `ω(x) = ‖x‖² / 2`, completing the square identifies the
Mirror-C minimizers with the proximal set of the scaled nonsmooth term at the
forward subgradient point `x - t • g`. For a real-valued mirror objective on a
nonempty closed convex set, the step is the metric projection of this point.
Consequently, admissible projected subgradient iterates form a mirror-descent
trajectory with the same subgradients and step sizes.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9
-/

@[expose] public section

noncomputable section

open InnerProductSpace (toDualMap)

universe u

namespace ReasLib.Optimization.Algorithms.MirrorDescent.Euclidean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Local declaration justification (source-local notation): the Euclidean quadratic expression is repeated in the promoted theorem statements and is intentionally private to this owner.
local notation "ω₂" => (fun z : E ↦ (((‖z‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)))

/-- In the Euclidean specialization `ω₂(x) = ‖x‖² / 2`, the Mirror-C problem functional evaluates to the inner-product linear form against `t • gradf - xk`. -/
theorem mirrorCProblemFunctionalHalfSquaredNormApply
    (xk gradf x : E) (t : ℝ) :
    mirror_c_problem_functional ω₂ xk (toDualMap ℝ E gradf) t x =
      inner ℝ (t • gradf - xk) x := by
  -- Evaluate the owner and identify the quadratic derivative with the Riesz map at `xk`.
  rw [mirror_c_problem_functional_apply]
  have hderiv :
      fderiv ℝ (fun y : E ↦ (ω₂ y).toReal) xk = toDualMap ℝ E xk := by
    change fderiv ℝ (fun y : E ↦ ‖y‖ ^ (2 : ℕ) / 2) xk = toDualMap ℝ E xk
    have hfd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ (2 : ℕ) / 2) (toDualMap ℝ E xk) xk := by
      convert! (((hasStrictFDerivAt_norm_sq xk).hasFDerivAt).const_smul (1 / 2 : ℝ)) using 1
      · funext y
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      · ext y
        simp [smul_apply, InnerProductSpace.toDualMap_apply_apply]
    exact hfd.fderiv
  rw [hderiv, InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply,
    inner_sub_left, real_inner_smul_left]

/-- At `ω₂(x) = ‖x‖² / 2`, the Mirror-C update objective is the proximal objective at `xk - t • gradf`, up to the additive constant `-‖xk - t • gradf‖² / 2`. -/
theorem mirrorCUpdateObjectiveHalfSquaredNormApply
    (g : E → EReal) (xk gradf x : E) (t : ℝ) :
    mirror_c_update_objective g ω₂ xk (toDualMap ℝ E gradf) t x =
      proximal_objective ((t : EReal) • g) (xk - t • gradf) x -
        (((‖xk - t • gradf‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) := by
  let u : E := xk - t • gradf
  have hu : t • gradf - xk = -u := by
    dsimp [u]
    abel
  have hquad := InnerProductSpace.half_norm_sub_sq_translate (0 : E) u x
  rw [sub_zero, sub_zero] at hquad
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hquad
  -- Complete the square around the forward point `u = xk - t • gradf`.
  have hreal :
      inner ℝ (t • gradf - xk) x + ‖x‖ ^ (2 : ℕ) / 2 =
        ‖x - u‖ ^ (2 : ℕ) / 2 - ‖u‖ ^ (2 : ℕ) / 2 := by
    rw [hu, inner_neg_left]
    nlinarith [hquad]
  have hcombine :
      (((inner ℝ (t • gradf - xk) x : ℝ) : EReal) + ω₂ x) =
        (((inner ℝ (t • gradf - xk) x + ‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) := by
    rw [show ω₂ x = (((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) by rfl, ← EReal.coe_add]
  have hrealEReal :
      (((inner ℝ (t • gradf - xk) x + ‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) =
        ((((‖x - u‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) -
          (((‖u‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))) := by
    rw [← EReal.coe_sub]
    exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) hreal
  have hhalfDistance :
      ((((1 / 2 : ℝ) * ‖x - u‖ ^ (2 : ℕ) : ℝ) : EReal)) =
        (((‖x - u‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) := by
    congr 1
    ring
  -- Rewrite the owner into the proximal objective and isolate the additive constant.
  calc
    mirror_c_update_objective g ω₂ xk (toDualMap ℝ E gradf) t x
        = (t : EReal) * g x + (((inner ℝ (t • gradf - xk) x : ℝ) : EReal) + ω₂ x) := by
            rw [
              mirror_c_update_objective_apply,
              mirrorCProblemFunctionalHalfSquaredNormApply,
              add_assoc,
              add_left_comm (((inner ℝ (t • gradf - xk) x : ℝ) : EReal)) ((t : EReal) * g x),
              ← add_assoc]
    _ = (t : EReal) * g x +
          ((((‖x - u‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) -
            (((‖u‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))) := by
              rw [hcombine, hrealEReal]
    _ = proximal_objective ((t : EReal) • g) u x -
          (((‖u‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) := by
            rw [proximal_objective_apply, Pi.smul_apply, smul_eq_mul, hhalfDistance]
            simp [sub_eq_add_neg, add_left_comm, add_comm]
    _ = proximal_objective ((t : EReal) • g) (xk - t • gradf) x -
          (((‖xk - t • gradf‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) := by
            simp [u]

-- Proof sketch: rewrite the canonical owner using
-- `mirror_c_update_objective_half_squared_norm_apply`; the additive constant does not change the
-- minimizer set, and `mem_proximal_mapping_iff` identifies minimizers of the proximal objective
-- with proximal-set membership.
/-- In a Euclidean space with `ω₂(x) = ‖x‖² / 2`, Mirror-C minimizers are exactly members of the scaled proximal set at `xk - t • gradf`. -/
theorem isMinOnMirrorCHalfSquaredNormUpdateIffMemScaledProx
    (g : E → EReal) (xk gradf xNext : E) (t : ℝ) :
    IsMinOn (mirror_c_update_objective g ω₂ xk (toDualMap ℝ E gradf) t) Set.univ xNext ↔
      xNext ∈ prox[((t : EReal) • g)] (xk - t • gradf) := by
  let u : E := xk - t • gradf
  rw [mem_proximal_mapping_iff]
  constructor
  · intro hmin
    have hconst : IsMinOn (fun _ : E ↦ ω₂ u) Set.univ xNext := isMinOn_const
    -- Add back the constant identified by the Euclidean normalization.
    convert hmin.add hconst using 1
    ext x
    rw [mirrorCUpdateObjectiveHalfSquaredNormApply]
    simpa [u] using
      (EReal.sub_add_cancel :
        (proximal_objective ((t : EReal) • g) (xk - t • gradf) x -
            (((‖xk - t • gradf‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))) +
              (((‖xk - t • gradf‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) =
          proximal_objective ((t : EReal) • g) (xk - t • gradf) x).symm
  · intro hmin
    have hconst : IsMinOn (fun _ : E ↦ -(ω₂ u)) Set.univ xNext := isMinOn_const
    -- Remove the same constant to recover the original Mirror-C owner.
    convert hmin.add hconst using 1
    ext x
    rw [mirrorCUpdateObjectiveHalfSquaredNormApply]
    simp [u, sub_eq_add_neg, add_assoc]

section RealEuclidean

open scoped Gradient

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

-- Local declaration justification (source-local notation): this private notation keeps the repeated Euclidean mirror map readable in the owner
local notation "ω₂real" => (fun z : F ↦ ‖z‖ ^ (2 : ℕ) / 2)

/-- Evaluating the canonical mirror-descent objective at the half-squared-norm mirror map yields its inner-product form. -/
@[simp] theorem mdObjectiveHalfSqApply (x g y : F) (t : ℝ) :
    mirror_descent_update_objective ω₂real x g t y = inner ℝ (t • g - x) y + ω₂real y := by
  rw [mirror_descent_update_objective_apply, gradient_half_squared_norm_div_two]

/-- Completing the square expresses the Euclidean mirror-descent objective as a translated half-squared distance minus a constant. -/
theorem mdObjectiveEqHalfSqDist (x g y : F) (t : ℝ) :
    mirror_descent_update_objective ω₂real x g t y =
      ‖y - (x - t • g)‖ ^ (2 : ℕ) / 2 - ‖x - t • g‖ ^ (2 : ℕ) / 2 := by
  let u : F := x - t • g
  have hquad := InnerProductSpace.half_norm_sub_sq_translate (0 : F) u y
  rw [mdObjectiveHalfSqApply]
  have hu : t • g - x = -u := by dsimp [u]; abel
  rw [hu, inner_neg_left]
  change -inner ℝ u y + ‖y‖ ^ (2 : ℕ) / 2 = ‖y - u‖ ^ (2 : ℕ) / 2 - ‖u‖ ^ (2 : ℕ) / 2
  rw [sub_zero, sub_zero] at hquad
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hquad
  nlinarith [hquad]

/-- Adding the translated half-squared norm normalizes the objective to a half-squared distance. -/
@[simp] theorem mdObjectiveHalfSqAddConstApply (x g y : F) (t : ℝ) :
    mirror_descent_update_objective ω₂real x g t y + ω₂real (x - t • g) = ‖y - (x - t • g)‖ ^ (2 : ℕ) / 2 := by
  rw [mdObjectiveEqHalfSqDist]
  ring_nf

/-- The normalized Euclidean mirror-descent objective agrees pointwise with the translated half-squared distance. -/
theorem mdObjectiveHalfSqAddConstEq (x g : F) (t : ℝ) :
    (fun y : F ↦ mirror_descent_update_objective ω₂real x g t y + ω₂real (x - t • g)) =
      fun y : F ↦ ‖y - (x - t • g)‖ ^ (2 : ℕ) / 2 := by
  funext y; exact mdObjectiveHalfSqAddConstApply x g y t

/-- Subtracting the translated half-squared norm recovers the Euclidean mirror-descent objective. -/
@[simp] theorem halfSqDistAddNegConstEqMdObjective (x g y : F) (t : ℝ) :
    ‖y - (x - t • g)‖ ^ (2 : ℕ) / 2 + -(ω₂real (x - t • g)) =
      mirror_descent_update_objective ω₂real x g t y := by
  change ‖y - (x - t • g)‖ ^ (2 : ℕ) / 2 - ‖x - t • g‖ ^ (2 : ℕ) / 2 = _
  exact (mdObjectiveEqHalfSqDist x g y t).symm

/-- On any feasible set, the Euclidean mirror-descent and translated distance objectives have the same minimizers. -/
theorem mdHalfSqStepIffDistStep (C : Set F) (x g xNext : F) (t : ℝ) :
    IsMinOn (mirror_descent_update_objective ω₂real x g t) C xNext ↔
      IsMinOn (fun y : F ↦ ‖y - (x - t • g)‖ ^ (2 : ℕ) / 2) C xNext := by
  constructor
  · intro hmin
    have hconst : IsMinOn (fun _ : F ↦ ω₂real (x - t • g)) C xNext := isMinOn_const
    convert! hmin.add hconst using 1
    ext y; exact (mdObjectiveHalfSqAddConstApply x g y t).symm
  · intro hmin
    have hconst : IsMinOn (fun _ : F ↦ -(ω₂real (x - t • g))) C xNext := isMinOn_const
    convert! hmin.add hconst using 1
    ext y; exact (halfSqDistAddNegConstEqMdObjective x g y t).symm

/-- Under nonempty closed convex feasibility, the Euclidean mirror-descent minimizer is the metric projection of the translated point. -/
theorem mdHalfSqStepIffProjection (C : Set F) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (x g xNext : F) (t : ℝ) (hxNext : xNext ∈ C) :
    IsMinOn (mirror_descent_update_objective ω₂real x g t) C xNext ↔
      xNext = projectionPoint C hC_nonempty hC_closed hC_convex (x - t • g) := by
  constructor
  · intro hmin
    have hproj := (mdHalfSqStepIffDistStep C x g xNext t).mp hmin
    exact eq_projectionPoint_of_mem_isMinOn C hC_nonempty hC_closed hC_convex (x - t • g) hxNext hproj
  · intro hEq
    subst xNext
    exact (mdHalfSqStepIffDistStep C x g _ t).mpr
      (projectionPoint_isMinOn C hC_nonempty hC_closed hC_convex (x - t • g))

/-- On a nonempty closed convex set, the admissible projected-subgradient iterates
from a feasible point form a mirror-descent trajectory for the half-squared norm,
with the same subgradients and stepsizes. -/
theorem projectedSubgradient_isMirrorDescentTrajectory
    (f : F → ℝ) (C : Set F) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → F) (t : ℕ → ℝ) (x0 : C)
    (h : projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0) :
    is_mirror_descent_trajectory f (fun z : F ↦ ‖z‖ ^ (2 : ℕ) / 2) C
      (projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0)
      (fun k ↦ g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k))
      t := by
  let iterates := projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0
  intro k
  -- Feasibility follows from the subtype recursion at both the current and the next iterate.
  refine ⟨⟨(iterates k).property, mem_subdifferential_domain_halfSquaredNorm (iterates k : F)⟩,
    (h k).1, (h k).2, ?_⟩
  -- The ambient successor equation gives exactly the projection in the mirror-descent step.
  exact (mdHalfSqStepIffProjection C hC_nonempty hC_closed hC_convex
    (iterates k) (g k (iterates k)) (iterates (k + 1)) (t k) (iterates (k + 1)).property).2
      (projected_subgradient_method_iterate_succ C hC_nonempty hC_closed hC_convex g t x0 k)

end RealEuclidean

end ReasLib.Optimization.Algorithms.MirrorDescent.Euclidean
