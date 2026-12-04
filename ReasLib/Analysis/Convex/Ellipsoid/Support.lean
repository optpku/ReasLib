/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Support of ellipsoids and quadratic sublevel sets

A linear functional attains its maximum on a positive-definite centered ellipsoid, with value
given by the square root of the shape quadratic form in the functional's direction. This
formula yields a criterion for containment in an affine halfspace. Completing the square
gives the support of a nonempty affine quadratic sublevel set as the sum of a translation
term and the support of the corresponding centered ellipsoid.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Section 5.4.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 13.
-/

public section

/-- For a symmetric positive-definite matrix `A`, the linear functional
`x ↦ inner ℝ c x` attains its maximum on the centered ellipsoid with shape matrix
`A⁻¹`, equivalently on the unit ball of the norm induced by `A`. The maximum is
the square root of the quadratic form of `A⁻¹` at `c`. -/
theorem isGreatest_inner_image_centeredEllipsoid
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (c : EuclideanSpace ℝ (Fin n)) :
    IsGreatest
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' affineEllipsoid A⁻¹ 0)
      (Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c))) := by
  let p := positiveDefMatrixNorm A hA
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hball : affineEllipsoid A⁻¹ 0 = p.closedBall 0 1 := by
    ext x
    rw [mem_affineEllipsoid_iff, sub_zero, Matrix.nonsing_inv_nonsing_inv A hdet,
      Seminorm.mem_closedBall_zero]
    change inner ℝ (A.toEuclideanLin x) x ≤ 1 ↔ positiveDefMatrixNorm A hA x ≤ 1
    rw [show positiveDefMatrixNorm A hA x = Real.sqrt (inner ℝ (A.toEuclideanLin x) x)
      from positiveDefMatrixNorm_def ⟨A, hA⟩ x]
    have hquad : 0 ≤ inner ℝ (A.toEuclideanLin x) x := by
      rw [real_inner_comm x (A.toEuclideanLin x), Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x.ofLp
    constructor
    · intro hx
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa only [one_pow] using hx⟩
    · intro hx
      calc
        inner ℝ (A.toEuclideanLin x) x = Real.sqrt (inner ℝ (A.toEuclideanLin x) x) ^ 2 :=
          (Real.sq_sqrt hquad).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
        _ = 1 := one_pow 2
  have hvalue : p.dualNorm c = Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c)) :=
    positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv ⟨A, hA⟩ c
  obtain ⟨u, hu, hu_value, hmax⟩ :=
    Seminorm.dualNorm_attained_on_closedBall (positiveDefMatrixNorm A hA) c
  rw [hball, ← hvalue, ← hu_value]
  refine ⟨⟨u, hu, rfl⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact isMaxOn_iff.mp hmax x hx

open scoped RealInnerProductSpace

/-- For a positive-definite shape matrix `H` and nonnegative center slack `b - ⟪a, v⟫`,
every point `x` of the ellipsoid with shape `H` and center `v` satisfies `⟪a, x⟫ ≤ b`
if and only if the quadratic form of `H` at `a` is at most the squared center slack. -/
theorem affine_le_on_affineEllipsoid_iff
    {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hβ : 0 ≤ b - ⟪a, v⟫) (hH : H.PosDef) :
    (∀ x ∈ affineEllipsoid H v, ⟪a, x⟫ ≤ b) ↔
      ⟪a, H.toEuclideanLin a⟫ ≤ (b - ⟪a, v⟫) ^ (2 : ℕ) := by
  let β := b - ⟪a, v⟫
  have htranslate :
      (∀ x ∈ affineEllipsoid H v, ⟪a, x⟫ ≤ b) ↔
        ∀ y ∈ affineEllipsoid H 0, ⟪a, y⟫ ≤ β := by
    constructor
    · intro hx y hy
      have hmem : v + y ∈ affineEllipsoid H v := by
        rw [mem_affineEllipsoid_iff] at hy ⊢
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy
      apply le_sub_iff_add_le.mpr
      simpa only [inner_add_right, add_comm] using hx (v + y) hmem
    · intro hy x hx
      have hmem : x - v ∈ affineEllipsoid H 0 := by
        rw [mem_affineEllipsoid_iff] at hx ⊢
        simpa only [sub_zero] using hx
      have hxy : ⟪a, x - v⟫ ≤ b - ⟪a, v⟫ := hy (x - v) hmem
      have hxsplit : ⟪a, x⟫ = ⟪a, x - v⟫ + ⟪a, v⟫ := by
        rw [← inner_add_right, sub_add_cancel]
      rw [hxsplit]
      exact le_sub_iff_add_le.mp hxy
  have hcentered :
      (∀ y ∈ affineEllipsoid H 0, ⟪a, y⟫ ≤ β) ↔
        Real.sqrt ⟪a, H.toEuclideanLin a⟫ ≤ β := by
    have hmax : IsGreatest
        ((fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪a, y⟫) '' affineEllipsoid H 0)
        (Real.sqrt ⟪a, H.toEuclideanLin a⟫) := by
      have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
      simpa only [Matrix.nonsing_inv_nonsing_inv H hdet] using
        isGreatest_inner_image_centeredEllipsoid H⁻¹ hH.inv a
    constructor
    · intro hy
      rcases hmax.1 with ⟨y, hy_mem, hy_eq⟩
      rw [← hy_eq]
      exact hy y hy_mem
    · intro hmax_le y hy
      exact le_trans (hmax.2 ⟨y, hy, rfl⟩) hmax_le
  rw [htranslate, hcentered, Real.sqrt_le_iff]
  exact ⟨And.right, fun h ↦ ⟨hβ, h⟩⟩

open scoped EllipsoidNotation PositiveDefMatrixNorm

/-- The extended-real support of the centered ellipsoid with positive-definite shape matrix
`H` equals the primal `H`-norm of the direction. -/
lemma SupportFunction.primal_affineEllipsoid_zero_eq_norm {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    SupportFunction.support_function_primal (E(H, 0)) x = (‖x‖[⟨H, hH⟩] : EReal) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hmax :
      IsGreatest ((fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x y) '' E(H, 0))
        (Real.sqrt (inner ℝ x (H.toEuclideanLin x))) := by
    simpa only [Matrix.nonsing_inv_nonsing_inv H hdet] using
      isGreatest_inner_image_centeredEllipsoid H⁻¹ hH.inv x
  rw [SupportFunction.support_function_primal_apply_eq_sSup, positiveDefMatrixNorm_def,
    real_inner_comm x (H.toEuclideanLin x)]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      ((real_inner_comm x y).le.trans (hmax.2 ⟨y, hy, rfl⟩))
  · obtain ⟨y, hy, hvalue⟩ := hmax.1
    exact le_sSup ⟨y, hy,
      congrArg (fun r : ℝ ↦ (r : EReal)) ((real_inner_comm x y).trans hvalue)⟩
