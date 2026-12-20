/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
public import Mathlib.Analysis.Convex.Exposed
import ReasLib.LinearAlgebra.Matrix.Kernel
import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints

/-!
# Extreme rays of pointed polyhedral cones are exposed

In a pointed polyhedral cone in real coordinates, each extreme ray is
an exposed face. The proof uses independent rows active along the ray.
Their common kernel is the line through the ray generator, and
pointedness restricts that line to the nonnegative ray inside the cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.12.
-/

public section

open scoped Matrix

variable {n : ℕ}

/-- Every extreme ray of a pointed polyhedral cone in real coordinates is an exposed face. -/
theorem IsExtremeRayOfCone.isExposed_of_polyhedral_pointed
    (C : Set (Fin n → ℝ))
    (hC_polyhedral : is_polyhedral_cone C)
    (hC_pointed : is_pointed ℝ C)
    {d : Fin n → ℝ}
    (hd_extreme : IsExtremeRayOfCone C d) :
    IsExposed ℝ C (Conic.ray ℝ d) := by
  rcases is_polyhedral_cone_iff.mp hC_polyhedral with ⟨m, A, hC_eq⟩
  rw [hC_eq] at hC_pointed hd_extreme ⊢
  have hd_ne : d ≠ 0 := extremeRay_ne_zero hd_extreme
  have hd_mem : d ∈ primal_feasible_region A 0 := hd_extreme.mem
  obtain ⟨I, hI_active, hI_independent⟩ :=
    (Matrix.isExtremeRay_iff_exists_independent_active_rows
      A hC_pointed hd_mem hd_ne).mp hd_extreme
  let F : Set (Fin n → ℝ) := active_constraint_face A 0 (Set.range I)
  have hF_eq : F = Conic.ray ℝ d := by
    apply Set.Subset.antisymm
    · intro z hzF
      have hz_mem : z ∈ primal_feasible_region A 0 :=
        mem_polyhedron_of_mem_active_constraint_face hzF
      have hz_active : ∀ i : Fin (n - 1), (A *ᵥ z) (I i) = 0 := by
        intro i
        exact (mem_active_constraint_face_iff.mp hzF).1 (I i) ⟨i, rfl⟩
      have hz_span :=
        Matrix.mem_span_singleton_of_selected_rows_zero A hd_ne I hI_active hI_independent
          hz_active
      rcases Submodule.mem_span_singleton.mp hz_span with ⟨μ, rfl⟩
      have hμ_nonneg : 0 ≤ μ := by
        by_contra hμ
        have hμ_neg : μ < 0 := lt_of_not_ge hμ
        have hnegd_mem : -d ∈ primal_feasible_region A 0 := by
          have hscaled :=
            matrix_polyhedral_cone_nonneg_smul_mem A hz_mem
              (inv_nonneg.mpr (neg_nonneg.mpr hμ_neg.le))
          have hscale : (-μ)⁻¹ • (μ • d) = -d := by
            rw [smul_smul]
            have hμ_ne : μ ≠ 0 := hμ_neg.ne
            rw [inv_neg, neg_mul, inv_mul_cancel₀ hμ_ne, neg_one_smul]
          rwa [hscale] at hscaled
        have hd_lineality : d ∈ linealitySpace ℝ (primal_feasible_region A 0) :=
          mem_linealitySpace_of_mem_cone_and_neg
            ⟨matrix_polyhedral_cone_pointedCone A, rfl⟩ hd_mem hnegd_mem
        exact hd_ne ((is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hC_pointed) d hd_lineality)
      exact Conic.mem_ray_iff.mpr ⟨μ, hμ_nonneg, rfl⟩
    · intro z hz
      rcases Conic.mem_ray_iff.mp hz with ⟨μ, hμ, rfl⟩
      apply mem_active_constraint_face_iff.mpr
      constructor
      · intro j hj
        rcases hj with ⟨i, rfl⟩
        simp [Matrix.mulVec_smul, hI_active i]
      · intro j _
        exact (matrix_polyhedral_cone_nonneg_smul_mem A hd_mem hμ) j
  rw [← hF_eq]
  exact active_constraint_face_isExposed A 0 (Set.range I)
