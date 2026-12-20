/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Support functions of linear fibers

A nonempty fiber of a real linear map is a translate of its kernel by any
feasible point. Its support at a dual functional is evaluation at that point
plus the extended indicator of the range of the dual map. Thus the support
is finite exactly on that range.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2.
-/

@[expose] public section

namespace SupportFunction

open scoped Pointwise

/-- A linear fiber is a translate of the kernel through any feasible
base point. -/
theorem linear_fiber_eq_singleton_add_ker
    {E : Type*} {F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (x0 : E) (c : F) (hx0 : L x0 = c) :
    {x : E | L x = c} = ({x0} : Set E) + (LinearMap.ker L : Set E) := by
  ext x
  constructor
  · intro hx
    -- Rewrite a feasible point as the base point plus a kernel vector.
    refine Set.mem_add.2 ⟨x0, by simp, x - x0, ?_, ?_⟩
    · simpa [LinearMap.mem_ker] using
        show L (x - x0) = 0 by
          calc
            L (x - x0) = L x - L x0 := by rw [map_sub]
            _ = c - c := by rw [hx, hx0]
            _ = 0 := sub_self c
    · abel
  · intro hx
    rcases Set.mem_add.1 hx with ⟨u, hu, z, hz, rfl⟩
    rcases Set.mem_singleton_iff.1 hu with rfl
    have hz' : L z = 0 := by simpa [LinearMap.mem_ker] using hz
    -- Adding a kernel vector to a chosen solution preserves feasibility.
    simpa using
      show L (u + z) = c by
        rw [map_add, hx0, hz', add_zero]

/-- The support function of a singleton is evaluation at its unique
point. -/
theorem support_function_singleton
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x0 : E) (ξ : Module.Dual ℝ E) :
    SupportFunction.support_function ({x0} : Set E) ξ = (ξ x0 : EReal) := by
  -- The image set is a singleton, so its unique element is automatically greatest.
  have hmax :
      IsGreatest ((fun x : E ↦ (ξ x : EReal)) '' ({x0} : Set E)) (ξ x0 : EReal) := by
    constructor
    · exact ⟨x0, by simp, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_singleton_iff.1 hx with rfl
      simp
  exact SupportFunction.support_function_eq_of_isGreatest_image ({x0} : Set E) ξ hmax

/-- The support function of the fiber of a real linear map through a feasible point
is evaluation at that point plus the extended indicator of the range of the dual map. -/
theorem support_function_linear_fiber_eq_eval_add_indicator_dual_range
    {E : Type*} {F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (x0 : E) (c : F) (hx0 : L x0 = c) (ξ : Module.Dual ℝ E) :
    SupportFunction.support_function ({x : E | L x = c}) ξ =
      (ξ x0 : EReal) + extendedIndicator (Set.range L.dualMap) ξ := by
  have hcone : IsCone (LinearMap.ker L : Set E) := by
    rw [isCone_iff_smul_mem]
    intro a _ha x hx
    exact Submodule.smul_mem _ a hx
  have hzero : (0 : E) ∈ (LinearMap.ker L : Set E) := by
    simp
  -- Translate the affine fiber to a singleton plus the kernel, then rewrite the kernel support.
  calc
    SupportFunction.support_function ({x : E | L x = c}) ξ
        = SupportFunction.support_function (({x0} : Set E) + (LinearMap.ker L : Set E)) ξ := by
            rw [← linear_fiber_eq_singleton_add_ker L x0 c hx0]
    _ = SupportFunction.support_function ({x0} : Set E) ξ +
          SupportFunction.support_function (LinearMap.ker L : Set E) ξ := by
            simpa using
              congrFun
                (SupportFunction.support_function_minkowski_sum_eq_add
                  ({x0} : Set E) (LinearMap.ker L : Set E))
                ξ
    _ = (ξ x0 : EReal) + SupportFunction.support_function (LinearMap.ker L : Set E) ξ := by
            rw [support_function_singleton]
    _ = (ξ x0 : EReal) +
          extendedIndicator (polar_cone (LinearMap.ker L : Set E)) ξ := by
            congr 1
            simpa only [SupportFunction.support_function] using
              congrFun (support_function_eq_indicatorFunction_polarCone
                (LinearMap.ker L : Set E) hcone hzero) ξ
    _ = (ξ x0 : EReal) +
          extendedIndicator (Set.range L.dualMap) ξ := by
            have hrange :
                polar_cone (LinearMap.ker L : Set E) = Set.range L.dualMap := by
              have hpolar :
                  (polar_cone (LinearMap.ker L : Set E) : Set (Module.Dual ℝ E)) =
                    ((LinearMap.ker L).dualAnnihilator : Set (Module.Dual ℝ E)) := by
                simpa using
                  congrArg
                    (fun K : PointedCone ℝ (Module.Dual ℝ E) => (K : Set (Module.Dual ℝ E)))
                    (polar_cone_submodule_eq_dualAnnihilator (W := LinearMap.ker L))
              calc
                polar_cone (LinearMap.ker L : Set E)
                    = ((LinearMap.ker L).dualAnnihilator : Set (Module.Dual ℝ E)) := by
                      exact hpolar
                _ = (LinearMap.range L.dualMap : Set (Module.Dual ℝ E)) := by
                  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
                _ = Set.range L.dualMap := LinearMap.coe_range L.dualMap
            rw [hrange]

end SupportFunction
