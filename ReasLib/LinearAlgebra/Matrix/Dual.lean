/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen, Zhiyan Wang, Yijie Wang, Yunxi Duan
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Star.Real

/-!
# Dot products and matrix dual maps

Every real linear functional on a finite coordinate space is a dot product
with its values on the standard basis. The module gives the corresponding
coordinate formulas for affine functionals and for linear functionals on a
coordinate space times an extra real coordinate. A dot product with a nonzero
vector takes every real value.

Under the dot-product equivalence with the algebraic dual, the dual map of
matrix-vector multiplication is multiplication by the transpose. Its range
corresponds to the range of the transpose.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 2 and 4.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 2, 12, and 15.
-/

@[expose] public section

universe u

open Matrix

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The sum of the coordinate scalar functionals on a finite real coordinate space
is the algebraic dual functional given by the dot product. -/
theorem lsum_toSpanSingleton_eq_dotProductEquiv (y : ι → ℝ) :
    LinearMap.lsum ℝ (fun _ : ι ↦ ℝ) ℝ
        (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i)) =
      dotProductEquiv ℝ ι y := by
  ext x
  simp [LinearMap.lsum_apply, dotProductEquiv, dotProduct, mul_comm]

/-- The dot product with a fixed vector is linear in the left argument. -/
theorem isLinearMap_dotProduct_left (n : Nat) (b : Fin n → ℝ) :
    IsLinearMap ℝ (fun x : Fin n → ℝ => x ⬝ᵥ b) := by
  have h : (fun x : Fin n → ℝ => x ⬝ᵥ b) =
      (dotProductEquiv ℝ (Fin n) b : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
    funext x
    exact dotProduct_comm x b
  rw [h]
  exact (dotProductEquiv ℝ (Fin n) b).isLinear

/-- A nonzero vector has positive dot product with itself. -/
lemma dotProduct_self_pos_of_ne_zero {n : Nat} {b : Fin n → Real} (hb : b ≠ 0) : 0 < b ⬝ᵥ b := by
  have hb' : (0 < b ⬝ᵥ b ↔ b ≠ 0) := by
    simpa using (Matrix.dotProduct_self_star_pos_iff (v := b))
  exact hb'.2 hb

/-- For nonzero `b`, there is a vector with prescribed dot product with `b`. -/
lemma exists_dotProduct_eq_of_ne_zero (n : Nat) (b : Fin n → Real) (β : Real) (hb : b ≠ 0) :
    ∃ x0 : Fin n → Real, x0 ⬝ᵥ b = β := by
  have hbpos : 0 < b ⬝ᵥ b := dotProduct_self_pos_of_ne_zero (b := b) hb
  have hbne : b ⬝ᵥ b ≠ 0 := ne_of_gt hbpos
  refine ⟨(β / (b ⬝ᵥ b)) • b, ?_⟩
  rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hbne]

end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable section

open scoped Classical in
/-- The dual-space realization of `Range(Bᵀ)` under the canonical dot-product equivalence
`ℝⁿ ≃ (ℝⁿ)*`, obtained from the range of the transpose matrix linear map. -/
def transpose_range_dual (B : Matrix ι κ ℝ) : Set (Module.Dual ℝ (κ → ℝ)) :=
  dotProductEquiv ℝ κ '' (LinearMap.range Bᵀ.mulVecLin : Set (κ → ℝ))

open scoped Classical in
/-- A dual vector lies in `transpose_range_dual B` exactly when it is represented by `Bᵀ *ᵥ z` for
some `z`. -/
@[simp] theorem mem_transpose_range_dual
    (B : Matrix ι κ ℝ) (y : Module.Dual ℝ (κ → ℝ)) :
    y ∈ transpose_range_dual B ↔ ∃ z : ι → ℝ, dotProductEquiv ℝ κ (Bᵀ *ᵥ z) = y := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases LinearMap.mem_range.1 hv with ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Bᵀ *ᵥ z, LinearMap.mem_range.2 ⟨z, rfl⟩, rfl⟩

open scoped Classical in
/-- The dual-space image of the transpose range is the range of the transpose matrix map
followed by the dot-product linear equivalence. -/
@[simp] theorem transpose_range_dual_eq_set_range (B : Matrix ι κ ℝ) :
    transpose_range_dual B =
      Set.range (((dotProductEquiv ℝ κ).toLinearMap).comp Bᵀ.mulVecLin) := by
  ext y
  simp [mem_transpose_range_dual, Set.mem_range, Matrix.mulVec_transpose]

end

namespace Matrix

/-- Transporting a coordinate dual vector through `B.mulVecLin.dualMap`
corresponds to multiplying by `Bᵀ` before applying `dotProductEquiv`. -/
theorem mulVecLin_dualMap_apply_dotProductEquiv
    {R : Type*} [CommSemiring R] [DecidableEq ι] [DecidableEq κ]
    (B : Matrix ι κ R) (z : ι → R) :
    B.mulVecLin.dualMap (dotProductEquiv R ι z) =
      dotProductEquiv R κ (Bᵀ *ᵥ z) := by
  apply LinearMap.ext
  intro x
  -- Compare both dual vectors by evaluating them on an arbitrary `x`.
  calc
    B.mulVecLin.dualMap (dotProductEquiv R ι z) x
        = dotProduct z (B *ᵥ x) := by
            simp [LinearMap.dualMap_apply, dotProductEquiv]
    _ = dotProduct (Bᵀ *ᵥ z) x := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = dotProductEquiv R κ (Bᵀ *ᵥ z) x := by
          simp [dotProductEquiv]

open scoped Classical in
/-- The range of the algebraic dual map of `B.mulVecLin` is the dual-space realization
of `Range(Bᵀ)`. -/
theorem range_mulVecLin_dualMap_eq_transpose_range_dual
    (B : Matrix ι κ ℝ) :
    (LinearMap.range B.mulVecLin.dualMap : Set (Module.Dual ℝ (κ → ℝ))) =
      transpose_range_dual B := by
  ext y
  constructor
  · intro hy
    rcases LinearMap.mem_range.1 hy with ⟨φ, rfl⟩
    -- Represent the source dual vector by coordinates, then transport through the dual map.
    refine (mem_transpose_range_dual B _).2 ?_
    refine ⟨(dotProductEquiv ℝ ι).symm φ, ?_⟩
    simpa using
      (mulVecLin_dualMap_apply_dotProductEquiv (B := B) ((dotProductEquiv ℝ ι).symm φ)).symm
  · intro hy
    rcases (mem_transpose_range_dual B y).1 hy with ⟨z, rfl⟩
    -- A transpose-range witness gives an explicit preimage in the dual-map range.
    exact LinearMap.mem_range.2 ⟨dotProductEquiv ℝ ι z,
      mulVecLin_dualMap_apply_dotProductEquiv (B := B) z⟩

end Matrix

end
