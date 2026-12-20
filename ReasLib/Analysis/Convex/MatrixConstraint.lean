/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.ConstraintSet
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.SupportFunction.LinearFiber
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Support functions of affine matrix constraints

A particular solution `x₀` of `B x = b` translates the kernel of
`B` onto the solution set, adding evaluation at `x₀` to the kernel's
support function. For a finite real matrix, the kernel's polar cone is
the range of the transpose viewed in the dual space. Thus the support
function of the affine fiber is evaluation at `x₀` plus the extended
indicator of that range.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 2.
-/

public section

open Matrix
open scoped Pointwise

section

variable {ι κ : Type*} [Fintype κ]

/-- Translating the homogeneous solution set by a particular solution `x₀` adds the evaluation
`y ↦ y x₀` to the support function. -/
theorem support_affine_linear_constraint_set_eq_eval_add_homogeneous
    (B : Matrix ι κ ℝ) (b : ι → ℝ) (x₀ : κ → ℝ)
    (hx₀ : x₀ ∈ affine_linear_constraint_set B b) :
    SupportFunction.support_function (affine_linear_constraint_set B b) =
      fun y ↦ (y x₀ : EReal) +
        SupportFunction.support_function (homogeneous_linear_constraint_set B) y := by
  have hx₀Eq : B.mulVecLin x₀ = b := (mem_affine_linear_constraint_set B b x₀).1 hx₀
  have hfiber : affine_linear_constraint_set B b =
      ({x₀} : Set (κ → ℝ)) + homogeneous_linear_constraint_set B :=
    SupportFunction.linear_fiber_eq_singleton_add_ker B.mulVecLin x₀ b hx₀Eq
  rw [hfiber, SupportFunction.support_function_minkowski_sum_eq_add]
  funext y
  change SupportFunction.support_function ({x₀} : Set (κ → ℝ)) y + _ = _
  rw [SupportFunction.support_function_singleton]

end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The polar cone of the homogeneous solution set `ker B` is the dual-space image of
`Range(Bᵀ)`. -/
theorem polar_cone_homogeneous_linear_constraint_set_eq_transpose_range_dual
    (B : Matrix ι κ ℝ) :
    polar_cone (homogeneous_linear_constraint_set B) = transpose_range_dual B := by
  calc
    (polar_cone (homogeneous_linear_constraint_set B) : Set (Module.Dual ℝ (κ → ℝ))) =
        ((LinearMap.ker B.mulVecLin).dualAnnihilator : Set (Module.Dual ℝ (κ → ℝ))) := by
          rw [homogeneous_linear_constraint_set, polar_cone_submodule_eq_dualAnnihilator]
          rfl
    _ = (LinearMap.range B.mulVecLin.dualMap : Set (Module.Dual ℝ (κ → ℝ))) := by
          rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    _ = transpose_range_dual B := Matrix.range_mulVecLin_dualMap_eq_transpose_range_dual B

/-- If `x₀` satisfies `B x₀ = b`, the support function of the fiber is evaluation at `x₀`
plus the extended indicator of the dual-space realization of `Range(Bᵀ)`. -/
theorem support_affine_linear_constraint_set_eq_eval_add_indicator_dual
    (B : Matrix ι κ ℝ) (b : ι → ℝ) (x₀ : κ → ℝ)
    (hx₀ : x₀ ∈ affine_linear_constraint_set B b) :
    SupportFunction.support_function (affine_linear_constraint_set B b) =
      fun y ↦ (y x₀ : EReal) + (δ_ (transpose_range_dual B)) y := by
  have hx₀Eq : B.mulVecLin x₀ = b := (mem_affine_linear_constraint_set B b x₀).1 hx₀
  funext y
  rw [← Matrix.range_mulVecLin_dualMap_eq_transpose_range_dual, LinearMap.coe_range]
  exact SupportFunction.support_function_linear_fiber_eq_eval_add_indicator_dual_range
    B.mulVecLin x₀ b hx₀Eq y

end
