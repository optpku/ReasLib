/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
import ReasLib.Analysis.Matrix.EuclideanAction
public import ReasLib.Analysis.Convex.SupportFunction.EuclideanBall
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

open scoped MatrixOrder Pointwise

namespace Ellipsoid

/-- Completing the square in a positive definite quadratic sublevel gives center
`-Q⁻¹ a` and slack `(1/2) * ⟪a, Q⁻¹ a⟫ - α`. -/
theorem mem_quadraticSublevel_iff {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (α : ℝ) (hQ : Q.PosDef) :
    let C : Set (Fin n → ℝ) :=
      {x | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x + α ≤ 0}
    let b : Fin n → ℝ := -((Q⁻¹).mulVec a)
    let β : ℝ := (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) - α
    ∀ x, x ∈ C ↔ (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤ β := by
  classical
  intro C b β x
  have hQdet : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det (A := Q)).1 (by simpa using hQ.isUnit)
  have hQsymm : Q.transpose = Q := by
    -- For real matrices, `IsHermitian` is `transpose` symmetry.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (show Q.conjTranspose = Q from hQ.1)
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  set d : Fin n → ℝ := (Q⁻¹).mulVec a with hd
  have hQd : Q.mulVec d = a := by
    calc
      Q.mulVec d = (Q * Q⁻¹).mulVec a := by
        simp [d, Matrix.mulVec_mulVec]
      _ = a := by simp [hQ_mul_inv]
  have hdot_dx : dotProduct d (Q.mulVec x) = dotProduct a x := by
    calc
      dotProduct d (Q.mulVec x) = dotProduct (Q.transpose.mulVec d) x := by
        exact (Matrix.dotProduct_transpose_mulVec Q x d).symm.trans (dotProduct_comm _ _)
      _ = dotProduct (Q.mulVec d) x := by simp [hQsymm]
      _ = dotProduct a x := by simp [hQd]
  have hdot_xd : dotProduct x (Q.mulVec d) = dotProduct a x := by
    calc
      dotProduct x (Q.mulVec d) = dotProduct (Q.mulVec d) x := by
        simpa using (dotProduct_comm x (Q.mulVec d))
      _ = dotProduct a x := by simp [hQd]
  have hdot_dd : dotProduct d (Q.mulVec d) = dotProduct a ((Q⁻¹).mulVec a) := by
    calc
      dotProduct d (Q.mulVec d) = dotProduct d a := by simp [hQd]
      _ = dotProduct a d := by simpa using (dotProduct_comm d a)
      _ = dotProduct a ((Q⁻¹).mulVec a) := by simp [d]
  have hxb : x - b = x + d := by
    simp [b, d, sub_eq_add_neg]
  have hexpand :
      (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) =
        (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x +
          (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) := by
    have hquad :
        dotProduct (x + d) (Q.mulVec (x + d)) =
          dotProduct x (Q.mulVec x) + dotProduct a x + dotProduct a x +
            dotProduct a ((Q⁻¹).mulVec a) := by
      calc
        dotProduct (x + d) (Q.mulVec (x + d)) =
            dotProduct x (Q.mulVec x) + dotProduct x (Q.mulVec d) +
              dotProduct d (Q.mulVec x) + dotProduct d (Q.mulVec d) := by
              simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_assoc, add_left_comm,
                add_comm]
        _ = dotProduct x (Q.mulVec x) + dotProduct a x + dotProduct a x +
              dotProduct a ((Q⁻¹).mulVec a) := by
              simp [hdot_dx, hdot_xd, hdot_dd, add_assoc, add_comm]
    calc
      (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) =
          (1 / 2 : ℝ) * dotProduct (x + d) (Q.mulVec (x + d)) := by simp [hxb]
      _ =
          (1 / 2 : ℝ) *
            (dotProduct x (Q.mulVec x) + dotProduct a x + dotProduct a x +
              dotProduct a ((Q⁻¹).mulVec a)) := by
            simp [hquad]
      _ =
          (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x +
            (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) := by
            ring
  constructor
  · intro hxC
    have hxC' : (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x + α ≤ 0 := by
      simpa [C] using hxC
    have : (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤
        (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) - α := by
      -- Rearrange using the expansion.
      have := hxC'
      linarith [hexpand]
    simpa [β] using this
  · intro hxβ
    have hxβ' :
        (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤
          (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) - α := by
      simpa [β] using hxβ
    have : (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x + α ≤ 0 := by
      linarith [hexpand, hxβ']
    simpa [C] using this

/-- Nonemptiness of the elliptic set forces the radius parameter `β` to be nonnegative. -/
private theorem slack_nonneg_of_quadraticSublevel_nonempty {n : Nat}
    (Q : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) (hQ : Q.PosDef) :
    let C : Set (Fin n → ℝ) :=
      {x | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x + α ≤ 0}
    let β : ℝ := (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) - α
    Set.Nonempty C → 0 ≤ β := by
  classical
  dsimp
  intro hCne
  let b : Fin n → ℝ := -((Q⁻¹).mulVec a)
  rcases hCne with ⟨x, hxC⟩
  have hxβ :
      (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤
        (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) - α :=
    by
      simpa [b] using
        (Ellipsoid.mem_quadraticSublevel_iff (Q := Q) (a := a) (α := α) hQ x).1 hxC
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) := by
    have : 0 ≤ dotProduct (x - b) (Q.mulVec (x - b)) :=
      by simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (x - b)
    nlinarith
  exact le_trans hnonneg hxβ

/-- The dot products in direction `xStar` over a centered quadratic sublevel are
bounded above when `Q` is positive definite and the slack `β` is nonnegative. -/
theorem bddAbove_dotProduct_centeredSublevel {n : Nat}
    (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (xStar : Fin n → ℝ) (hQ : Q.PosDef) (hβ : 0 ≤ β) :
    BddAbove (Set.image (fun x : Fin n → ℝ => dotProduct x xStar)
      {x : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β}) := by
  classical
  obtain ⟨M, hM, hfactor⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (Matrix.isStrictlyPositive_iff_posDef.mpr hQ)
  have hQeq : Q = M.transpose * M := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hfactor
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det (A := M)).1 hM
  have hMinvMul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  set D : Set (Fin n → ℝ) := {x : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β}
  set Ball : Set (Fin n → ℝ) := {y : Fin n → ℝ | Real.sqrt (dotProduct y y) ≤ (1 : ℝ)}
  set lam : ℝ := Real.sqrt (2 * β)
  set w : Fin n → ℝ := (M⁻¹).transpose.mulVec xStar
  refine ⟨lam * Real.sqrt (dotProduct w w), ?_⟩
  intro r hr
  rcases hr with ⟨x, hxD, rfl⟩
  -- Let `z = M x`, so `x = M⁻¹ z` and `z` lies in the scaled unit ball.
  set z : Fin n → ℝ := M.mulVec x
  have hxpre : x = (M⁻¹).mulVec z := by
    have : (M⁻¹).mulVec z = x := by
      calc
        (M⁻¹).mulVec z = (M⁻¹).mulVec (M.mulVec x) := by simp [z]
        _ = (M⁻¹ * M).mulVec x := by simp [Matrix.mulVec_mulVec]
        _ = x := by simp [hMinvMul]
    simpa using this.symm
  have hz_mem : z ∈ lam • Ball := by
    -- Transfer the quadratic inequality to `z`.
    have hquad :
        dotProduct x (Q.mulVec x) = dotProduct z z := by
      calc
        dotProduct x (Q.mulVec x) = dotProduct x ((M.transpose * M).mulVec x) := by simp [hQeq]
        _ = dotProduct x (M.transpose.mulVec (M.mulVec x)) := by simp [Matrix.mulVec_mulVec]
        _ = dotProduct z z := by
          have :=
            (Matrix.dotProduct_transpose_mulVec (M.transpose) (M.mulVec x) (x)).symm
          simpa [z, dotProduct_comm] using this
    have hz' : z ∈ {z : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct z z ≤ β} := by
      have hx' : (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β := by simpa [D] using hxD
      -- membership in `{z | ...}` is the defining inequality
      simpa [hquad] using hx'
    -- Use the ball characterization lemma.
    have hball :
        {z : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct z z ≤ β} = lam • Ball := by
      simpa [lam, Ball] using
        (SupportFunction.half_dotProduct_sublevel_eq_smul_unitBall (n := n) (β := β) hβ)
    -- rewrite the defining set as a scaled ball
    rw [← hball]
    exact hz'
  -- Bound the dot product via the unit-ball bound.
  have hzmem : z ∈ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) + (lam • Ball) := by
    simpa using
      (Set.add_mem_add (show (0 : Fin n → ℝ) ∈ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) by simp)
        hz_mem)
  have hbound :=
    SupportFunction.dotProduct_le_of_mem_translated_smul_unitBall
      (n := n) (a := (0 : Fin n → ℝ)) (x := w) (z := z) (lam := lam) (hlam := by simp [lam])
      (by simpa [Ball] using hzmem)
  have hdot : dotProduct x xStar = dotProduct w z := by
    -- `xStar ⋅ (M⁻¹ z) = (M⁻¹ᵀ xStar) ⋅ z`
    calc
      dotProduct x xStar = dotProduct ((M⁻¹).mulVec z) xStar := by simp [hxpre]
      _ = dotProduct xStar ((M⁻¹).mulVec z) := by simp [dotProduct_comm]
      _ = dotProduct w z := by
        exact (Matrix.dotProduct_transpose_mulVec M⁻¹ z xStar).symm.trans (dotProduct_comm _ _)
  -- Conclude.
  simpa [hdot, dotProduct_comm, w, lam, z] using hbound

end Ellipsoid

namespace SupportFunction

/-- For positive definite `Q` and nonnegative `β`, the real support of the centered
sublevel `{x | (1/2) ⟪x, Qx⟫ ≤ β}` is `√(2β ⟪xStar, Q⁻¹ xStar⟫)`. -/
theorem real_centeredQuadraticSublevel {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (xStar : Fin n → ℝ) (hQ : Q.PosDef) (hβ : 0 ≤ β) :
    supportFunction {x : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β} xStar =
      Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
  classical
  obtain ⟨M, hM, hfactor⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (Matrix.isStrictlyPositive_iff_posDef.mpr hQ)
  have hQeq : Q = M.transpose * M := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hfactor
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det (A := M)).1 hM
  have hMinvMul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hMmulInv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  set Ball : Set (Fin n → ℝ) := {y : Fin n → ℝ | Real.sqrt (dotProduct y y) ≤ (1 : ℝ)}
  set lam : ℝ := Real.sqrt (2 * β)
  have hlam : 0 ≤ lam := by simp [lam]
  -- Express the ellipsoid as a linear image of `lam • Ball`.
  have hball :
      {z : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct z z ≤ β} = lam • Ball := by
    simpa [lam, Ball] using
      (SupportFunction.half_dotProduct_sublevel_eq_smul_unitBall (n := n) (β := β) hβ)
  have hD :
      {x : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β} =
        (fun z => (M⁻¹).mulVec z) '' (lam • Ball) := by
    ext x
    constructor
    · intro hx
      set z : Fin n → ℝ := M.mulVec x
      have hxpre : x = (M⁻¹).mulVec z := by
        have : (M⁻¹).mulVec z = x := by
          calc
            (M⁻¹).mulVec z = (M⁻¹).mulVec (M.mulVec x) := by simp [z]
            _ = (M⁻¹ * M).mulVec x := by simp [Matrix.mulVec_mulVec]
            _ = x := by simp [hMinvMul]
        simpa using this.symm
      have hquad :
          dotProduct x (Q.mulVec x) = dotProduct z z := by
        calc
          dotProduct x (Q.mulVec x) = dotProduct x ((M.transpose * M).mulVec x) := by
            simp [hQeq]
          _ = dotProduct x (M.transpose.mulVec (M.mulVec x)) := by simp [Matrix.mulVec_mulVec]
          _ = dotProduct z z := by
            have :=
              (Matrix.dotProduct_transpose_mulVec (M.transpose) (M.mulVec x) (x)).symm
            simpa [z, dotProduct_comm] using this
      have hz : (1 / 2 : ℝ) * dotProduct z z ≤ β := by
        simpa [hquad] using hx
      have hzmem : z ∈ lam • Ball := by
        rw [← hball]
        exact hz
      exact ⟨z, hzmem, hxpre.symm⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : (1 / 2 : ℝ) * dotProduct z z ≤ β := by
        have hzset : z ∈ {z : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct z z ≤ β} := by
          -- Rewrite the goal to match `hz : z ∈ lam • Ball`.
          rw [hball]
          exact hz
        simpa using hzset
      have hMz : M.mulVec ((M⁻¹).mulVec z) = z := by
        calc
          M.mulVec ((M⁻¹).mulVec z) = (M * M⁻¹).mulVec z := by simp [Matrix.mulVec_mulVec]
          _ = z := by simp [hMmulInv]
      have hquad :
          dotProduct ((M⁻¹).mulVec z) (Q.mulVec ((M⁻¹).mulVec z)) = dotProduct z z := by
        have hQmul :
            Q.mulVec ((M⁻¹).mulVec z) = M.transpose.mulVec z := by
          calc
            Q.mulVec ((M⁻¹).mulVec z) = (M.transpose * M).mulVec ((M⁻¹).mulVec z) := by
              simp [hQeq]
            _ = M.transpose.mulVec (M.mulVec ((M⁻¹).mulVec z)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = M.transpose.mulVec z := by simp [hMz]
        calc
          dotProduct ((M⁻¹).mulVec z) (Q.mulVec ((M⁻¹).mulVec z)) =
              dotProduct ((M⁻¹).mulVec z) (M.transpose.mulVec z) := by simp [hQmul]
          _ = dotProduct (M.mulVec ((M⁻¹).mulVec z)) z := by
              simpa [dotProduct_comm] using
                (Matrix.dotProduct_transpose_mulVec (M.transpose) (z) ((M⁻¹).mulVec z)).symm
          _ = dotProduct z z := by simp [hMz]
      have : (1 / 2 : ℝ) * dotProduct ((M⁻¹).mulVec z) (Q.mulVec ((M⁻¹).mulVec z)) ≤ β := by
        simpa [hquad.symm] using hz'
      simpa using this
  -- Reduce via the linear-image lemma and the unit-ball formula.
  calc
    supportFunction {x : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β} xStar =
        supportFunction ((fun z => (M⁻¹).mulVec z) '' (lam • Ball)) xStar := by
          simpa using
            congrArg (fun S : Set (Fin n → ℝ) => supportFunction S xStar) hD
    _ = supportFunction (lam • Ball) ((M⁻¹).transpose.mulVec xStar) := by
          simpa using
            (SupportFunction.real_image_mulVec (A := M⁻¹) (C := lam • Ball) (x := xStar))
    _ = Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
          -- Use the unit-ball support function and rewrite the induced quadratic form.
          have hBallSupp :
              supportFunction (lam • Ball) ((M⁻¹).transpose.mulVec xStar) =
                lam * Real.sqrt (dotProduct ((M⁻¹).transpose.mulVec xStar) ((M⁻¹).transpose.mulVec xStar)) := by
            have h0 :
                supportFunction (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) + (lam • Ball))
                    ((M⁻¹).transpose.mulVec xStar) =
                  dotProduct ((M⁻¹).transpose.mulVec xStar) (0 : Fin n → ℝ) +
                    lam * Real.sqrt (dotProduct ((M⁻¹).transpose.mulVec xStar) ((M⁻¹).transpose.mulVec xStar)) := by
              simpa [Ball] using
                (SupportFunction.supportFunction_translated_smul_unitBall (n := n) (a := (0 : Fin n → ℝ))
                  (x := (M⁻¹).transpose.mulVec xStar) (lam := lam) hlam)
            simpa [zero_add, add_zero] using h0
          -- Identify `Q⁻¹` with `M⁻¹ * (M⁻¹)ᵀ`.
          have hQinv : Q⁻¹ = M⁻¹ * (M⁻¹).transpose := by
            rw [hQeq, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
          have h2β : 0 ≤ 2 * β := by nlinarith [hβ]
          have hdot :
              dotProduct ((M⁻¹).transpose.mulVec xStar) ((M⁻¹).transpose.mulVec xStar) =
                dotProduct xStar ((Q⁻¹).mulVec xStar) := by
            have htmp :
                dotProduct xStar ((M⁻¹ * (M⁻¹).transpose).mulVec xStar) =
                  dotProduct ((M⁻¹).transpose.mulVec xStar) ((M⁻¹).transpose.mulVec xStar) := by
              simpa [Matrix.mulVec_mulVec, dotProduct_comm] using
                (Matrix.dotProduct_transpose_mulVec (M⁻¹) ((M⁻¹).transpose.mulVec xStar) (xStar)).symm
            calc
              dotProduct ((M⁻¹).transpose.mulVec xStar) ((M⁻¹).transpose.mulVec xStar) =
                  dotProduct xStar ((M⁻¹ * (M⁻¹).transpose).mulVec xStar) := by
                    simpa using htmp.symm
              _ = dotProduct xStar ((Q⁻¹).mulVec xStar) := by simp [hQinv]
          have hsqrt :
              lam * Real.sqrt (dotProduct xStar ((Q⁻¹).mulVec xStar)) =
                Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
            have := (Real.sqrt_mul h2β (dotProduct xStar ((Q⁻¹).mulVec xStar))).symm
            simpa [lam, mul_assoc] using this
          -- Finish.
          have : supportFunction (lam • Ball) ((M⁻¹).transpose.mulVec xStar) =
              Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
            -- Start from the unit-ball formula.
            have : supportFunction (lam • Ball) ((M⁻¹).transpose.mulVec xStar) =
                lam * Real.sqrt (dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
              simpa [hdot, hQinv] using hBallSupp
            simpa [hsqrt] using this
          simpa using this

/-- For the elliptic convex set

`C = {x | (1/2) ⟪x, Qx⟫ + ⟪a, x⟫ + α ≤ 0}`,

where `Q` is a positive definite symmetric matrix, one has (assuming `C ≠ ∅`)

`δ^*(xStar | C) = ⟪b, xStar⟫ + (2β ⟪xStar, Q⁻¹ xStar⟫)^{1/2}`,

where `b = -Q⁻¹ a` and `β = (1/2) ⟪a, Q⁻¹ a⟫ - α`. -/
theorem real_affineQuadraticSublevel {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (α : ℝ) (xStar : Fin n → ℝ) (hQ : Q.PosDef) :
    let C : Set (Fin n → ℝ) :=
      {x |
        (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct a x + α ≤ 0}
    let b : Fin n → ℝ := -((Q⁻¹).mulVec a)
    let β : ℝ := (1 / 2 : ℝ) * dotProduct a ((Q⁻¹).mulVec a) - α
    Set.Nonempty C →
      supportFunction C xStar =
        dotProduct xStar b + Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
  classical
  intro C b β hCne
  have hβnonneg : 0 ≤ β := by
    simpa [C, b, β] using
      (Ellipsoid.slack_nonneg_of_quadraticSublevel_nonempty (Q := Q) (a := a) (α := α) hQ (by simpa [C] using hCne))
  let D : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) ≤ β}
  have hcomp :
      ∀ x, x ∈ C ↔ (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤ β := by
    simpa [C, b, β] using
      (Ellipsoid.mem_quadraticSublevel_iff (Q := Q) (a := a) (α := α) hQ)
  have hCeq : C = ({b} : Set (Fin n → ℝ)) + D := by
    ext x
    constructor
    · intro hxC
      have hxD : x - b ∈ D := by
        have hxβ : (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤ β := (hcomp x).1 hxC
        simpa [D] using hxβ
      refine ⟨b, by simp, x - b, hxD, ?_⟩
      abel_nf
    · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      have hx₁' : x₁ = b := by simpa using hx₁
      subst x₁
      have hx₂ineq : (1 / 2 : ℝ) * dotProduct x₂ (Q.mulVec x₂) ≤ β := by
        simpa [D] using hx₂
      have hxβ :
          (1 / 2 : ℝ) * dotProduct ((b + x₂) - b) (Q.mulVec ((b + x₂) - b)) ≤ β := by
        simpa [add_sub_cancel_left] using hx₂ineq
      exact (hcomp (b + x₂)).2 hxβ
  have hDne : Set.Nonempty D := by
    rcases hCne with ⟨x, hxC⟩
    have hxβ : (1 / 2 : ℝ) * dotProduct (x - b) (Q.mulVec (x - b)) ≤ β := (hcomp x).1 hxC
    exact ⟨x - b, by simpa [D] using hxβ⟩
  have hbdd₁ :
      BddAbove (Set.image (fun x : Fin n → ℝ => dotProduct x xStar) ({b} : Set (Fin n → ℝ))) := by
    classical
    simp [Set.image_singleton]
  have hbdd₂ :
      BddAbove (Set.image (fun x : Fin n → ℝ => dotProduct x xStar) D) := by
    simpa [D] using
      (Ellipsoid.bddAbove_dotProduct_centeredSublevel (Q := Q) (β := β) (xStar := xStar)
        hQ hβnonneg)
  have hdelta_add :
      supportFunction (({b} : Set (Fin n → ℝ)) + D) xStar =
        supportFunction ({b} : Set (Fin n → ℝ)) xStar + supportFunction D xStar := by
    simpa using
      (supportFunction_add_of_bddAbove (C₁ := ({b} : Set (Fin n → ℝ))) (C₂ := D)
        (xStar := xStar) (hC₁ne := by simp) (hC₂ne := hDne) hbdd₁ hbdd₂)
  have hδD :
      supportFunction D xStar = Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
    simpa [D] using
      (SupportFunction.real_centeredQuadraticSublevel (Q := Q) (β := β) (xStar := xStar) hQ hβnonneg)
  calc
    supportFunction C xStar = supportFunction (({b} : Set (Fin n → ℝ)) + D) xStar := by simp [hCeq]
    _ = supportFunction ({b} : Set (Fin n → ℝ)) xStar + supportFunction D xStar := hdelta_add
    _ = dotProduct xStar b + Real.sqrt (2 * β * dotProduct xStar ((Q⁻¹).mulVec xStar)) := by
      simp [SupportFunction.real_singleton, hδD]

end SupportFunction
