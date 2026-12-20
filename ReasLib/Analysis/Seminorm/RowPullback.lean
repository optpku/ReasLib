/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Seminorm.Separated
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Seminorms pulled back along a row map

A finite family of vectors in a real inner-product space defines a linear map
whose coordinates are the inner products with those vectors. Pulling back
the Euclidean norm gives the square root of the sum of the squared inner
products. If the family spans the space, only the zero vector is orthogonal
to every row, so the pullback seminorm is a norm.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

public section

open scoped BigOperators
open InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} (a : Fin m → E)

namespace InnerProductSpace

/-- The Euclidean row map records the inner products with a finite family `a` as coordinates. -/
@[expose] noncomputable def rowInnerMap : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap).comp
    (LinearMap.pi fun i ↦ (innerSL ℝ (a i)).toLinearMap))

/-- The `i`-th coordinate of the row map is the inner product with `a i`. -/
@[simp] theorem rowInnerMap_apply (x : E) (i : Fin m) :
    rowInnerMap a x i = inner ℝ (a i) x := by
  -- The chosen row map is definitionally the coordinate family `i ↦ ⟪aᵢ, x⟫`.
  simp [rowInnerMap]

end InnerProductSpace

-- Proof sketch: rewrite the pullback seminorm as the Euclidean norm of the finite row map
-- `((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap).comp
--   (LinearMap.pi fun i ↦ (innerSL ℝ (a i)).toLinearMap)` applied to `x`, then expand the
-- Euclidean norm coordinatewise.
/-- The canonical Euclidean pullback seminorm attached to `a` evaluates to the square root of the
summed squared inner products `∑ i ⟪aᵢ, x⟫²`. -/
theorem pullbackSeminorm_eq_sqrt_sum_inner_sq (x : E) :
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap).comp
          (LinearMap.pi fun i ↦ (innerSL ℝ (a i)).toLinearMap))
    p x =
      Real.sqrt (∑ i : Fin m, (inner ℝ (a i) x) ^ 2) := by
  -- Expand the pullback seminorm to the Euclidean norm of the row map.
  dsimp
  -- Then read that Euclidean norm coordinatewise.
  simpa [Real.norm_eq_abs, sq_abs] using
    (EuclideanSpace.norm_eq
      ((((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap).comp
          (LinearMap.pi fun i ↦ (innerSL ℝ (a i)).toLinearMap)) x))

/-- The Euclidean row pullback seminorm is a norm when the rows span the whole space. -/
theorem Seminorm.isNorm_comp_rowInnerMap_of_span_eq_top
    (hfull_row_rank : Submodule.span ℝ (Set.range a) = ⊤) :
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a)
    Seminorm.IsNorm p := by
  let p : Seminorm ℝ E := Seminorm.comp (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))) (rowInnerMap a)
  refine ⟨?_⟩
  intro x hx
  have hx_map : rowInnerMap a x = 0 := by
    apply norm_eq_zero.mp
    simpa [p] using hx
  -- The row map vanishing says that `x` is orthogonal to every row, hence to their span.
  have hx_orthogonal : x ∈ (Submodule.span ℝ (Set.range a))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        have hcoord : rowInnerMap a x i = 0 := by
          exact congrArg (fun v ↦ v i) hx_map
        simpa [rowInnerMap_apply] using hcoord
    | zero =>
        simp
    | add y z hy hz hy_zero hz_zero =>
        simp [inner_add_left, hy_zero, hz_zero]
    | smul c y hy hy_zero =>
        simp [real_inner_smul_left, hy_zero]
  have hx_top : x ∈ (⊤ : Submodule ℝ E)ᗮ := by
    simpa [hfull_row_rank] using hx_orthogonal
  rw [Submodule.top_orthogonal_eq_bot] at hx_top
  simpa using hx_top
