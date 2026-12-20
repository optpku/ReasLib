/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.LinearAlgebra.Matrix.AffineCorrection
public import ReasLib.LinearAlgebra.Matrix.ConstraintSet

/-!
# Projection onto affine linear constraints

When `A Aᵀ` is invertible, the set of nearest points to `x` in the
Euclidean fiber `A y = b` is the singleton with coordinate vector
`x - Aᵀ (A Aᵀ)⁻¹ (A x - b)`. The correction enforces the constraint
and is orthogonal to every feasible displacement.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

public section

open scoped Classical Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If `A * Aᵀ` is invertible, the set of nearest points in the Euclidean fiber
`A y = b` is the singleton given by the affine correction
`x - Aᵀ (A Aᵀ)⁻¹ (A x - b)` in coordinates. -/
lemma projection_mapping_affineLinearConstraintSet_eq_singleton
    (A : Matrix ι κ ℝ) (hAA : Invertible (A * Aᵀ)) (b : ι → ℝ) (x : EuclideanSpace ℝ κ) :
    P[((fun y : EuclideanSpace ℝ κ ↦ y.ofLp) ⁻¹' affine_linear_constraint_set A b)] x =
      {WithLp.toLp (p := (2 : ENNReal))
        (x.ofLp - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b)))} := by
  let C : Set (EuclideanSpace ℝ κ) := (fun y ↦ y.ofLp) ⁻¹' affine_linear_constraint_set A b
  let p0 : κ → ℝ := x.ofLp - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b))
  let p : EuclideanSpace ℝ κ := WithLp.toLp (p := (2 : ENNReal)) p0
  have hconvexX : Convex ℝ (affine_linear_constraint_set A b : Set (κ → ℝ)) := by
    simpa [affine_linear_constraint_set] using
      (convex_singleton b).linear_preimage A.mulVecLin
  have hconvex : Convex ℝ C := by
    simpa [C] using!
      hconvexX.linear_preimage ((WithLp.linearEquiv (2 : ENNReal) ℝ (κ → ℝ)).toLinearMap)
  have hp_memX : p0 ∈ affine_linear_constraint_set A b := by
    -- The explicit correction enforces the affine equations exactly.
    simpa only [mem_affine_linear_constraint_set, p0] using
      affine_correction_mulVec_eq A hAA b x.ofLp
  have hp_mem : p ∈ C := by
    simpa [C, p, p0] using hp_memX
  have hp_inner :
      ∀ y ∈ C, inner ℝ (x - p) (y - p) ≤ 0 := by
    intro y hy
    have hy_feasible : A *ᵥ y.ofLp = b := by
      exact (mem_affine_linear_constraint_set A b y.ofLp).1 hy
    have horth :
        dotProduct (y.ofLp - p0) (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b))) = 0 := by
      exact affine_correction_residual_orthogonal_to_feasible_directions
        A hAA b x.ofLp y.ofLp hy_feasible
    have hx_sub :
        x - p = WithLp.toLp (p := (2 : ENNReal))
          (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b))) := by
      ext i
      simp [p, p0]
    have hy_sub :
        y - p = WithLp.toLp (p := (2 : ENNReal)) (y.ofLp - p0) := by
      ext i
      simp [p, p0]
    -- Translate the row-space/kernel orthogonality back to the Euclidean inner product.
    calc
      inner ℝ (x - p) (y - p) =
          dotProduct (y.ofLp - p0) (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b))) := by
            rw [hx_sub, hy_sub]
            simpa [dotProduct] using
              (EuclideanSpace.inner_toLp_toLp
                (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b)))
                (y.ofLp - p0))
      _ = 0 := horth
      _ ≤ 0 := le_rfl
  exact (projection_mapping_eq_singleton_iff_inner_le_zero C hconvex x hp_mem).2 hp_inner
