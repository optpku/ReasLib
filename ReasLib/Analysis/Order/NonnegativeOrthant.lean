/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.PolarCone
public import ReasLib.Analysis.Convex.SupportFunction
import Mathlib.Geometry.Manifold.Instances.Real

/-! The nonnegative orthant in finite-dimensional real coordinate space. -/

/-- A vector belongs to the nonnegative orthant exactly when each of its coordinates is nonnegative. -/
public theorem mem_nonnegativeOrthant_iff (n : ℕ) {x : Fin n → ℝ} :
    x ∈ Set.Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  simp [Pi.le_def]

namespace NonnegativeOrthant

/-- The polar cone of the nonnegative orthant is the Euclidean-dual image of the
nonpositive orthant. -/
public theorem polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant (n : ℕ) :
    polar_cone (Set.Ici (0 : Fin n → ℝ)) =
      dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ) := by
  ext y
  constructor
  · intro hy
    refine ⟨(dotProductEquiv ℝ (Fin n)).symm y, ?_, by simp⟩
    intro i
    have hyi : y (Pi.single i (1 : ℝ)) ≤ 0 :=
      (mem_polar_cone _ _).mp hy (Pi.single i 1) (by simp)
    simpa [dotProductEquiv] using hyi
  · rintro ⟨v, hv, rfl⟩
    change dotProductEquiv ℝ (Fin n) v ∈ polar_cone (Set.Ici (0 : Fin n → ℝ))
    rw [mem_polar_cone]
    intro x hx
    simpa [dotProductEquiv, zero_dotProduct] using
      dotProduct_le_dotProduct_of_nonneg_right hv hx

/-- The support function of the nonnegative orthant is the indicator of its
Euclidean-dual nonpositive orthant. -/
public theorem support_function_nonnegative_orthant_eq_indicator_nonpositive_dual_orthant
    (n : ℕ) :
    SupportFunction.support_function (Set.Ici (0 : Fin n → ℝ)) =
      δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) := by
  calc
    SupportFunction.support_function (Set.Ici (0 : Fin n → ℝ))
        = δ_(polar_cone (Set.Ici (0 : Fin n → ℝ))) :=
          _root_.support_function_eq_indicatorFunction_polarCone (Set.Ici (0 : Fin n → ℝ))
            (by
              rw [isCone_iff_smul_mem]
              intro a ha x hx i
              simpa using mul_nonneg ha (hx i))
            (by simp)
    _ = δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) := by
          congr 1
          simpa using polar_cone_nonnegative_orthant_eq_image_nonpositive_orthant n

/-- The support function of the nonnegative orthant equals the indicator of the
image of the nonpositive orthant under the dot-product equivalence to the dual space. -/
public theorem support_function_eq_indicator_nonpositive (n : ℕ) :
    SupportFunction.support_function (Set.Ici (0 : Fin n → ℝ)) =
      δ_(dotProductEquiv ℝ (Fin n) '' Set.Iic (0 : Fin n → ℝ)) :=
  support_function_nonnegative_orthant_eq_indicator_nonpositive_dual_orthant n

open scoped Pointwise RealInnerProductSpace

/-- Unpack membership in the dual cone w.r.t. the pairing `-(innerₗ _)`. -/
private lemma mem_pointedConeDual_negInner_iff (n : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ (PointedCone.dual (R := ℝ) (-innerₗ (EuclideanSpace ℝ (Fin n))) K :
          Set (EuclideanSpace ℝ (Fin n))) ↔
      ∀ x, x ∈ K → ⟪x, y⟫ ≤ 0 := by
  constructor
  · intro hy x hx
    have hneg : 0 ≤ (-innerₗ (EuclideanSpace ℝ (Fin n))) x y := hy hx
    have hneg' : 0 ≤ -⟪x, y⟫ := by
      simpa [LinearMap.neg_apply, innerₗ_apply_apply] using hneg
    exact (neg_nonneg).1 hneg'
  · intro hy x hx
    have hxy : ⟪x, y⟫ ≤ 0 := hy x hx
    have hneg : 0 ≤ -⟪x, y⟫ := (neg_nonneg).2 hxy
    simpa [LinearMap.neg_apply, innerₗ_apply_apply] using hneg


/-- A vector in the dual cone of the nonnegative orthant has all coordinates nonpositive. -/
private lemma coord_nonpos_of_mem_dual_nonnegOrthant (n : ℕ) (y : EuclideanSpace ℝ (Fin n))
    (hy :
      y ∈ (PointedCone.dual (R := ℝ) (-innerₗ (EuclideanSpace ℝ (Fin n)))
            ({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))) :
    ∀ i, y i ≤ 0 := by
  classical
  intro i
  have hy' :
      ∀ x,
        x ∈ ({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) →
          ⟪x, y⟫ ≤ 0 :=
    (mem_pointedConeDual_negInner_iff (n := n)
          ({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) y).1 hy
  have hxmem :
      EuclideanSpace.single i (1 : ℝ) ∈
        ({x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 ≤ x j} : Set (EuclideanSpace ℝ (Fin n))) := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [PiLp.single_apply, h]
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), y⟫ ≤ 0 := hy' _ hxmem
  simpa [EuclideanSpace.inner_single_left] using hinner


/-- Membership in the negation of the nonnegative orthant is coordinatewise nonpositivity. -/
private lemma mem_neg_nonnegOrthant_iff_coord_nonpos (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ -({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) ↔
      ∀ i, y i ≤ 0 := by
  classical
  constructor <;> intro hy <;> simpa using hy


/-- If `x` has nonnegative coordinates and `y` has nonpositive coordinates, then `⟪x, y⟫ ≤ 0`. -/
private lemma inner_nonpos_of_coords_nonneg_nonpos (n : ℕ) (x y : EuclideanSpace ℝ (Fin n))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ 0) :
    ⟪x, y⟫ ≤ 0 := by
  classical
  -- Expand the inner product as a finite sum. On `EuclideanSpace`, the inner product is defined
  -- using the dot product with swapped arguments: `⟪x, y⟫ = ∑ i, y i * x i`.
  have hsum : ⟪x, y⟫ = ∑ i : Fin n, y i * x i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hsum]
  refine Finset.sum_nonpos ?_
  intro i hi
  exact mul_nonpos_of_nonpos_of_nonneg (hy i) (hx i)

/-- Under the negative real inner product, the polar cone of the nonnegative orthant
in Euclidean space is the nonpositive orthant. -/
public theorem polarCone_nonnegOrthant_eq_neg (n : ℕ) :
    (PointedCone.dual (R := ℝ) (-innerₗ (EuclideanSpace ℝ (Fin n)))
          ({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      -({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  ext y
  constructor
  · intro hy
    have hycoord : ∀ i, y i ≤ 0 :=
      coord_nonpos_of_mem_dual_nonnegOrthant (n := n) y hy
    exact (mem_neg_nonnegOrthant_iff_coord_nonpos (n := n) y).2 hycoord
  · intro hy
    have hycoord : ∀ i, y i ≤ 0 :=
      (mem_neg_nonnegOrthant_iff_coord_nonpos (n := n) y).1 hy
    refine
      (mem_pointedConeDual_negInner_iff (n := n)
            ({x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} : Set (EuclideanSpace ℝ (Fin n))) y).2
        ?_
    intro x hx
    exact
      inner_nonpos_of_coords_nonneg_nonpos (n := n) x y (hx := hx) (hy := hycoord)

end NonnegativeOrthant

namespace EuclideanQuadrant

/-- The nonnegative orthant in `EuclideanSpace ℝ (Fin n)` is closed. -/
public theorem isClosed_nonnegativeOrthant (n : ℕ) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := by
  rw [← range_euclideanQuadrant]
  exact (modelWithCornersEuclideanQuadrant n).isClosed_range

end EuclideanQuadrant
