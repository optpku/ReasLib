/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen, Zhiyan Wang, Yijie Wang, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Prod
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

/-- If some coefficient in a linear form is nonzero, we can choose the variables to make the form
arbitrarily large (even achieving any prescribed value up to a constant shift). -/
lemma exists_head_makes_linear_combo_arbitrarily_large {n : Nat} (coeff : Fin n → Real)
    (const : Real) (hcoeff : ∃ j : Fin n, coeff j ≠ 0) :
    ∀ μ : Real, ∃ xHead : Fin n → Real, μ ≤ (∑ j : Fin n, xHead j * coeff j) + const := by
  intro μ
  have hne : coeff ≠ 0 := by
    obtain ⟨j, hj⟩ := hcoeff
    intro h
    exact hj (congrFun h j)
  obtain ⟨xHead, hxHead⟩ := exists_dotProduct_eq_of_ne_zero n coeff (μ - const) hne
  refine ⟨xHead, le_of_eq ?_⟩
  change μ = (xHead ⬝ᵥ coeff) + const
  rw [hxHead, sub_add_cancel]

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

/-- If `b ≠ 0`, then `b ⬝ᵥ b ≠ 0`. -/
lemma dotProduct_self_ne_zero {n : Nat} (b : Fin n → Real) (hb : b ≠ 0) : b ⬝ᵥ b ≠ 0 := by
  intro h
  have : b = 0 := (dotProduct_self_eq_zero (v := b)).1 h
  exact hb this

/-- Every linear functional on a finite real coordinate space is a right dot product. -/
lemma linearMap_exists_dotProduct_representation {n : Nat} (φ : (Fin n → Real) →ₗ[ℝ] Real) :
    ∃ b : Fin n → Real, ∀ x : Fin n → Real, φ x = x ⬝ᵥ b := by
  let b := (dotProductEquiv ℝ (Fin n)).symm φ
  refine ⟨b, fun x => ?_⟩
  have hb : dotProductEquiv ℝ (Fin n) b = φ :=
    (dotProductEquiv ℝ (Fin n)).apply_symm_apply φ
  rw [← hb]
  change b ⬝ᵥ x = x ⬝ᵥ b
  exact dotProduct_comm _ _

/-- Any affine map `h : ℝ^n → ℝ` can be written as `x ↦ ⟪x,b⟫ - β`. -/
lemma affineMap_exists_dotProduct_sub {n : Nat} (h : AffineMap ℝ (Fin n → Real) Real) :
    ∃ (b : Fin n → Real) (β : Real), ∀ x : Fin n → Real, h x = x ⬝ᵥ b - β := by
  classical
  rcases linearMap_exists_dotProduct_representation (φ := h.linear) with ⟨b, hb⟩
  refine ⟨b, -(h 0), ?_⟩
  intro x
  have hdecomp : h x = h.linear x + h 0 := by
    have := congrArg (fun f : (Fin n → Real) → Real => f x) (AffineMap.decomp (f := h))
    simpa using this
  -- `h x = ⟪x,b⟫ + h 0 = ⟪x,b⟫ - (-(h 0))`.
  simp [hdecomp, hb, sub_eq_add_neg]

/-- Any linear functional on `Fin n → ℝ` is a dot product with its coordinates on the standard basis. -/
lemma linearMap_eq_dotProduct_piSingle {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∀ x, f x = (x ⬝ᵥ fun i => f (Pi.single i 1) : ℝ) := by
  intro x
  have hx := congrArg (fun g : (Fin n → ℝ) →ₗ[ℝ] ℝ => g x)
    ((dotProductEquiv ℝ (Fin n)).apply_symm_apply f)
  simpa [dotProductEquiv, dotProduct_comm] using hx.symm

/-- A real linear functional on `(Fin n → ℝ) × ℝ` is the dot product with its values
on the coordinate basis, plus the last coordinate times its value on `(0, 1)`. -/
theorem LinearMap.apply_finProdReal_eq_dotProduct_add_mul {n : ℕ}
    (φ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ) :
    ∀ p : (Fin n → ℝ) × ℝ,
      φ p = (p.1 ⬝ᵥ fun i => φ (Pi.single i 1, (0 : ℝ)) : ℝ) + p.2 * φ (0, 1) := by
  intro p
  have hvec :
      φ (p.1, (0 : ℝ)) = (p.1 ⬝ᵥ fun i => φ (Pi.single i 1, (0 : ℝ)) : ℝ) :=
    linearMap_eq_dotProduct_piSingle (φ.comp (LinearMap.inl ℝ (Fin n → ℝ) ℝ)) p.1
  have hheight : φ ((0 : Fin n → ℝ), p.2) = p.2 * φ (0, 1) := by
    simpa [Prod.smul_mk, smul_eq_mul] using map_smul φ p.2 ((0 : Fin n → ℝ), (1 : ℝ))
  calc
    φ p = φ ((p.1, (0 : ℝ)) + ((0 : Fin n → ℝ), p.2)) := by simp
    _ = _ := by rw [map_add, hvec, hheight]
