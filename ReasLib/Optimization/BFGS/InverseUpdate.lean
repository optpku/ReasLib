/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inverse BFGS updates

For a current inverse Hessian approximation `H`, a step `s`, and a
gradient difference `y`, the module gives the inverse BFGS update in
expanded, factorized, and residual forms. The factorized form sandwiches
`H` between rank-one perturbations of the identity and adds a multiple
of `s sᵀ`.

The update sends `y` to `s` when the curvature pairing is nonzero and
preserves positive definiteness under positive curvature. Starting from
the identity gives the memoryless update, with a Gram-matrix expression
plus a rank-one term.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 1.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

noncomputable section

open Matrix InnerProductSpace LinearMap
open scoped Matrix

namespace BFGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev inverseUpdateOperator (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  let H := Hk.toEuclideanLin
  let rho : ℝ := (inner ℝ γk δk)⁻¹
  let hγ := H γk
  let beta := 1 + inner ℝ hγ γk * rho
  H + (beta * rho) • rankOne ℝ δk δk -
    rho • (rankOne ℝ hγ δk + rankOne ℝ δk (adjoint H γk))

/-- `ΔHₖ` is the Broyden--Fletcher--Goldfarb--Shanno (BFGS) correction
`(βₖ / ⟪γₖ, δₖ⟫) δₖ δₖᵀ - (Hₖ γₖ δₖᵀ + δₖ γₖᵀ Hₖ) / ⟪γₖ, δₖ⟫`,
where `βₖ = 1 + ⟪Hₖ γₖ, γₖ⟫ / ⟪γₖ, δₖ⟫`. The inverse is total, so the
correction is zero when the curvature pairing vanishes. -/
def inverseCorrection (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  toEuclideanLin.symm (inverseUpdateOperator Hk γk δk - Hk.toEuclideanLin)

/-- The Euclidean action of the inverse BFGS correction expands into three rank-one terms. -/
theorem inverseCorrection_toEuclideanLin (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι) :
    (inverseCorrection Hk γk δk).toEuclideanLin =
      let H := Hk.toEuclideanLin
      let rho : ℝ := (inner ℝ γk δk)⁻¹
      let hγ := H γk
      let beta := 1 + inner ℝ hγ γk * rho
      (beta * rho) • rankOne ℝ δk δk -
        rho • (rankOne ℝ hγ δk + rankOne ℝ δk (adjoint H γk)) := by
  rw [inverseCorrection]
  simp only [LinearEquiv.apply_symm_apply]
  dsimp [inverseUpdateOperator]
  abel

/-- The BFGS update defines the next inverse-Hessian approximation by `Hₖ₊₁ = Hₖ + ΔHₖ`. -/
@[expose] def inverseUpdate (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Hk + inverseCorrection Hk γk δk

omit [DecidableEq ι] in
/-- Evaluating the adjoint on the same vector recovers the same
quadratic scalar as evaluating the original map. -/
private theorem inner_adjoint_apply_self_eq_inner_apply_self
    (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (γ : EuclideanSpace ℝ ι) :
    inner ℝ (LinearMap.adjoint H γ) γ = inner ℝ γ (H γ) := by
  exact LinearMap.adjoint_inner_left H γ γ

/-- The Euclidean action of the inverse BFGS update is the old action plus the expanded
rank-one correction. -/
theorem inverseUpdate_toEuclideanLin (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι) :
    (inverseUpdate Hk γk δk).toEuclideanLin =
      let H := Hk.toEuclideanLin
      let rho : ℝ := (inner ℝ γk δk)⁻¹
      let hγ := H γk
      let beta := 1 + inner ℝ hγ γk * rho
      H + (beta * rho) • rankOne ℝ δk δk -
        rho • (rankOne ℝ hγ δk + rankOne ℝ δk (adjoint H γk)) := by
  -- The updated operator is exactly the original map plus the canonical BFGS correction term.
  rw [inverseUpdate]
  rw [LinearEquiv.map_add]
  rw [inverseCorrection_toEuclideanLin]
  simp [sub_eq_add_neg, add_assoc]

/-- The inverse BFGS update has a self outer product of `s` and two mixed
terms involving the left and right actions of `H` on `y`. This expansion holds for arbitrary
`H` and all curvature pairings, including zero. -/
theorem inverseUpdate_eq_expandedForm
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    inverseUpdate H y s =
      H +
        ((1 + dotProduct y (Matrix.toEuclideanLin H y) / dotProduct s y) * (dotProduct s y)⁻¹) •
          Matrix.vecMulVec s s -
        (dotProduct s y)⁻¹ •
          (Matrix.vecMulVec s y * H + H * Matrix.vecMulVec y s) := by
  have hAdj : adjoint H.toEuclideanLin = H.transpose.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hCurvature : inner ℝ y s = dotProduct s y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hQuadratic : inner ℝ (H.toEuclideanLin y) y = dotProduct y (H.toEuclideanLin y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hRow : H.transpose.mulVec y.ofLp = Matrix.vecMul y.ofLp H := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hMatrix := congrArg Matrix.toEuclideanLin.symm (inverseUpdate_toEuclideanLin H y s)
  dsimp only at hMatrix
  rw [hAdj, hCurvature, hQuadratic] at hMatrix
  simp only [LinearEquiv.symm_apply_apply, map_add, map_sub, map_smul,
    InnerProductSpace.symm_toEuclideanLin_rankOne, star_trivial] at hMatrix
  rw [Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, add_comm (Matrix.vecMulVec s (Matrix.vecMul y H))]
  simpa only [div_eq_mul_inv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    hRow] using hMatrix

/-- Expanding the compact BFGS core produces the
usual rank-two-and-rank-one decomposition. -/
private lemma bfgsInverseCompactCore_eqExpanded
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (ρ : ℝ) :
    (1 - ρ • Matrix.vecMulVec s y) * H * (1 - ρ • Matrix.vecMulVec y s) =
      H - ρ • (Matrix.vecMulVec s y * H + H * Matrix.vecMulVec y s) +
        (ρ ^ 2 * dotProduct y (Matrix.toEuclideanLin H y)) • Matrix.vecMulVec s s := by
  -- Expand the compact core entrywise, then collapse the rank-one products with the
  -- canonical `vecMulVec` multiplication lemmas.
  ext i j
  simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.dotProduct_mulVec]
  ring_nf

/-- The compact inverse BFGS formula sandwiches `H` between two rank-one
corrections of the identity and adds the scaled self outer product of `s`. -/
theorem inverseUpdate_eq_compactForm (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    inverseUpdate H y s =
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H *
          (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
        (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
  rw [inverseUpdate_eq_expandedForm, bfgsInverseCompactCore_eqExpanded]
  ext i j
  simp [Matrix.vecMulVec_apply, div_eq_mul_inv]
  ring

/-- For symmetric `H`, the inverse BFGS update can be expressed using only the
residual `r = s - H y`, the step `s`, and their dot products with `y`.
The formula also holds when `sᵀy = 0`. -/
theorem inverseUpdate_eq_residualForm
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (hH : Matrix.IsSymm H) :
    inverseUpdate H y s =
      let r := s - Matrix.toEuclideanLin H y
      H + (dotProduct s y)⁻¹ • (Matrix.vecMulVec r s + Matrix.vecMulVec s r) -
        (dotProduct r y * (dotProduct s y)⁻¹ * (dotProduct s y)⁻¹) •
          Matrix.vecMulVec s s := by
  have hVecMul : Matrix.vecMul y H = Matrix.toEuclideanLin H y := by
    -- Symmetry turns the row-vector factor `yᵀ H` into the column-vector image `H y`.
    simpa [hH.eq] using Matrix.vecMul_transpose H y
  by_cases hsy : dotProduct s y = 0
  · -- When the secant denominator vanishes, both totalized formulas reduce to the same matrix.
    rw [inverseUpdate_eq_expandedForm]
    simp [hVecMul, hsy, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, sub_eq_add_neg,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · -- Otherwise expand the residual `r = s - H y` and compare the coefficients entrywise.
    rw [inverseUpdate_eq_expandedForm]
    ext i j
    simp [hVecMul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg, div_eq_mul_inv]
    rw [dotProduct_comm]
    field_simp [hsy]
    ring_nf

/-- Symmetry of `Hₖ` lets us swap `Hₖ` across the Euclidean inner
product. -/
private theorem isSymm_inner_toEuclideanLin_swap (Hk : Matrix ι ι ℝ) (hHk : Hk.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (Hk.toEuclideanLin y) = inner ℝ (Hk.toEuclideanLin x) y := by
  -- Transport matrix symmetry to the linear operator view and use the defining symmetric identity.
  have hsymm : (Hk.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := Hk)).2 (Matrix.isHermitian_iff_isSymm.mpr hHk)
  exact (hsymm x y).symm

/-- When `Hₖ` is symmetric, the BFGS operator has the standard
factorized form `(I - ρ δ γᵀ) Hₖ (I - ρ γ δᵀ) + ρ δ δᵀ`. -/
theorem inverseUpdate_toEuclideanLin_factorized (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι)
    (hHk : Hk.IsSymm) :
    (inverseUpdate Hk γk δk).toEuclideanLin =
      let H := Hk.toEuclideanLin
      let rho : ℝ := (inner ℝ γk δk)⁻¹
      (((1 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) - rho • rankOne ℝ δk γk) * H *
        ((1 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) - rho • rankOne ℝ γk δk)) +
        rho • rankOne ℝ δk δk := by
  -- Expand the factorization at a test vector and rewrite the mixed
  -- `⟪γₖ, Hₖ x⟫` term only once using symmetry of `Hₖ.toEuclideanLin`.
  rw [inverseUpdate_toEuclideanLin]
  dsimp
  have hsymm : (Hk.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := Hk)).2 (Matrix.isHermitian_iff_isSymm.mpr hHk)
  have hAdj : LinearMap.adjoint Hk.toEuclideanLin = Hk.toEuclideanLin :=
    hsymm.adjoint_eq
  -- Compare the two operators coordinatewise after one common expansion.
  apply LinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  funext i
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, rankOne_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Module.End.mul_apply, Module.End.one_apply,
    map_sub, map_smul]
  rw [hAdj, isSymm_inner_toEuclideanLin_swap Hk hHk γk γk,
    isSymm_inner_toEuclideanLin_swap Hk hHk γk x]
  ring

omit [DecidableEq ι] in
/-- The left BFGS rank-one perturbation is the adjoint of the
corresponding right perturbation. -/
private theorem rankOne_perturbation_adjoint (γk δk : EuclideanSpace ℝ ι) (rho : ℝ) :
    ((1 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) - rho • rankOne ℝ δk γk) =
      ((1 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) - rho • rankOne ℝ γk δk).adjoint := by
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, rankOne_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right]
  rw [real_inner_comm x γk]
  simp only [RCLike.conj_to_real]
  ring

/-- A positive-definite matrix yields a strictly positive Euclidean
quadratic form on every nonzero vector. -/
private theorem posDef_inner_toEuclideanLin_pos (Hk : Matrix ι ι ℝ) (hHkPosDef : Hk.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < inner ℝ x (Hk.toEuclideanLin x) := by
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
  apply hHkPosDef.dotProduct_mulVec_pos
  intro h
  apply hx
  exact WithLp.ofLp_injective 2 (h.trans (WithLp.ofLp_zero 2).symm)

/-- With positive curvature and positive-definite `Hₖ`, the inverse BFGS update has a strictly
positive Euclidean quadratic form on each nonzero vector. -/
theorem inverseUpdate_inner_pos (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι)
    (hHkPosDef : Hk.PosDef) (hγδ : 0 < inner ℝ γk δk) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < inner ℝ x ((inverseUpdate Hk γk δk).toEuclideanLin x) := by
  have hHkSymm : Hk.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHkPosDef.1
  let rho : ℝ := (inner ℝ γk δk)⁻¹
  let S : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := 1 - rho • rankOne ℝ γk δk
  have hrepr : (inverseUpdate Hk γk δk).toEuclideanLin =
      ((1 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) - rho • rankOne ℝ δk γk) *
        Hk.toEuclideanLin * S + rho • rankOne ℝ δk δk := by
    simpa [S, rho] using inverseUpdate_toEuclideanLin_factorized Hk γk δk hHkSymm
  -- The factorization exposes the transported vector `v = (I - ρ γ δᵀ) x`.
  rw [hrepr, rankOne_perturbation_adjoint γk δk rho]
  let v : EuclideanSpace ℝ ι := S x
  have hrho : 0 < rho := by
    dsimp [rho]
    exact inv_pos.mpr hγδ
  have hdecomp :
      inner ℝ x ((S.adjoint * Hk.toEuclideanLin * S + rho • rankOne ℝ δk δk) x) =
        inner ℝ v (Hk.toEuclideanLin v) + rho * (inner ℝ δk x)^2 := by
    -- Move the left factor across the inner product and collect the explicit rank-one term.
    dsimp [v]
    simp only [inner_add_right, inner_smul_right]
    rw [LinearMap.adjoint_inner_right, real_inner_comm x δk]
    ring
  rw [hdecomp]
  by_cases hv : v = 0
  · -- If the transported vector vanishes, the curvature term must carry the positivity.
    have hs : inner ℝ δk x ≠ 0 := by
      intro hs0
      apply hx
      simpa [v, S, LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply, hs0] using hv
    have hsq : 0 < (inner ℝ δk x)^2 := sq_pos_of_ne_zero hs
    have hterm : 0 < rho * (inner ℝ δk x)^2 := mul_pos hrho hsq
    simpa [hv] using hterm
  · -- Otherwise the conjugated positive-definite quadratic form is already strictly positive.
    have hmain : 0 < inner ℝ v (Hk.toEuclideanLin v) :=
      posDef_inner_toEuclideanLin_pos Hk hHkPosDef hv
    have hterm : 0 ≤ rho * (inner ℝ δk x)^2 := mul_nonneg hrho.le (sq_nonneg _)
    linarith

/-- The BFGS updated matrix remains symmetric when the current quasi-Newton matrix is symmetric. -/
-- Proof sketch: `Hₖ` is symmetric by hypothesis, `δₖ δₖᵀ` is symmetric, and if `Hₖ` is symmetric
-- then `(Hₖᵀ) γₖ = Hₖ γₖ`, so the mixed term in `ΔHₖ` is the sum of a matrix and its transpose.
theorem inverseUpdate_isSymm (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι) (hHk : Hk.IsSymm) :
    (inverseUpdate Hk γk δk).IsSymm := by
  apply Matrix.isHermitian_iff_isSymm.mp
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  let rho : ℝ := (inner ℝ γk δk)⁻¹
  let S : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := 1 - rho • rankOne ℝ γk δk
  have hrepr : (inverseUpdate Hk γk δk).toEuclideanLin =
      ((1 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) - rho • rankOne ℝ δk γk) *
        Hk.toEuclideanLin * S + rho • rankOne ℝ δk δk := by
    simpa [S, rho] using inverseUpdate_toEuclideanLin_factorized Hk γk δk hHk
  have hsymm : (Hk.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := Hk)).2 (Matrix.isHermitian_iff_isSymm.mpr hHk)
  -- Replace the left perturbation by the adjoint of the right perturbation.
  rw [hrepr, rankOne_perturbation_adjoint γk δk rho]
  have hconj : (S.adjoint * Hk.toEuclideanLin * S).IsSymmetric :=
    hsymm.adjoint_conj S
  have hrank : (rankOne ℝ δk δk).IsSymmetric := isSymmetric_rankOne_self δk
  have hrho : star rho = rho := star_trivial rho
  -- The factorized term is symmetric by conjugation, and the correction is a symmetric rank-one
  -- operator scaled by a real scalar.
  exact hconj.add (LinearMap.IsSymmetric.smul hrho hrank)

/-- The BFGS update of a positive-definite matrix is positive definite when
`inner ℝ γk δk > 0`. -/
-- Proof sketch: rewrite `inverseUpdate` in the standard factorized BFGS form and apply the
-- classical preservation argument using `⟪γₖ, δₖ⟫ > 0` and positive definiteness of `Hₖ`.
theorem inverseUpdate_posDef (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι)
    (hHkPosDef : Hk.PosDef) (hγδ : 0 < inner ℝ γk δk) :
    (inverseUpdate Hk γk δk).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact Matrix.isHermitian_iff_isSymm.mpr
      (inverseUpdate_isSymm Hk γk δk (Matrix.isHermitian_iff_isSymm.mp hHkPosDef.1))
  · intro x hx
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hy : y ≠ 0 := by
      intro h
      apply hx
      exact congrArg WithLp.ofLp h
    -- Transport the Euclidean-space inequality back to the matrix quadratic form.
    have hinner := inverseUpdate_inner_pos Hk γk δk hHkPosDef hγδ hy
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec] at hinner
    exact hinner

/-- The scalar BFGS secant coefficient simplifies to `1` once the
curvature denominator is nonzero. -/
private theorem secant_scalar_cleanup {a c : ℝ} (hc : c ≠ 0) :
    c * (c⁻¹ * (1 + c⁻¹ * a)) - c⁻¹ * a = 1 := by
  -- Clear the denominator and normalize the remaining scalar polynomial identity.
  field_simp [hc]
  ring

/-- The BFGS updated matrix satisfies the quasi-Newton secant equation whenever the curvature
denominator is nonzero. -/
-- Proof sketch: write `Hₖ₊₁ = Hₖ + ΔHₖ`, apply the two rank-one terms in `ΔHₖ` to `γₖ`, and use
-- the nonvanishing curvature denominator `⟪γₖ, δₖ⟫` to cancel the old image `Hₖ γₖ`.
theorem inverseUpdate_secant (Hk : Matrix ι ι ℝ) (γk δk : EuclideanSpace ℝ ι)
    (hγδ : inner ℝ γk δk ≠ 0) :
    (inverseUpdate Hk γk δk).toEuclideanLin γk = δk := by
  rw [inverseUpdate_toEuclideanLin]
  dsimp
  -- Expand the update on `γk` and cancel its old image using nonzero curvature.
  apply WithLp.ofLp_injective
  funext i
  let v := Hk.toEuclideanLin γk
  let c := inner ℝ δk γk
  have hc : c ≠ 0 := by
    dsimp [c]
    rwa [real_inner_comm]
  have hAdj : inner ℝ (adjoint Hk.toEuclideanLin γk) γk = inner ℝ v γk := by
    rw [inner_adjoint_apply_self_eq_inner_apply_self, real_inner_comm γk v]
  change v.ofLp i +
      ((1 + inner ℝ v γk * (inner ℝ γk δk)⁻¹) * (inner ℝ γk δk)⁻¹) *
        (c * δk.ofLp i) -
      (inner ℝ γk δk)⁻¹ *
        (c * v.ofLp i + inner ℝ (adjoint Hk.toEuclideanLin γk) γk * δk.ofLp i) =
    δk.ofLp i
  rw [hAdj, real_inner_comm δk γk]
  have hInv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  have hCoeff := secant_scalar_cleanup (a := inner ℝ v γk) hc
  linear_combination -(v.ofLp i) * hInv + δk.ofLp i * hCoeff

/-- Specializing the BFGS secant equation to consecutive iterates and gradients uses only the
curvature witness for that actual step data. -/
theorem inverseUpdate_step_secant
    (xk xNext gk gNext : EuclideanSpace ℝ ι) (Hk : Matrix ι ι ℝ)
    (hcurvature : inner ℝ (gNext - gk) (xNext - xk) ≠ 0) :
    (inverseUpdate Hk (gNext - gk) (xNext - xk)).toEuclideanLin (gNext - gk) =
      xNext - xk := by
  simpa using
    inverseUpdate_secant Hk (gNext - gk) (xNext - xk) hcurvature

section

variable {n : ℕ}

/-- The memoryless inverse BFGS matrix starts the inverse update from the identity,
using the displacement `s` and gradient difference `y`. -/
abbrev memorylessInverseUpdate (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  inverseUpdate 1 y s

/-- The memoryless inverse BFGS matrix is the product of the two rank-one perturbations
of the identity plus the scaled self outer product of `s`. The formula includes zero curvature. -/
theorem memorylessInverseUpdate_eq_product (s y : EuclideanSpace ℝ (Fin n)) :
    memorylessInverseUpdate s y =
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) *
          (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
        (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
  simpa only [mul_one] using inverseUpdate_eq_compactForm (1 : Matrix (Fin n) (Fin n) ℝ) s y

/-- The memoryless inverse BFGS matrix sends `y` to `s` when their curvature pairing
is nonzero, satisfying the inverse quasi-Newton secant equation. -/
theorem memorylessInverseUpdate_secant (s y : EuclideanSpace ℝ (Fin n))
    (hsy : dotProduct s y ≠ 0) :
    Matrix.toEuclideanLin (memorylessInverseUpdate s y) y = s := by
  apply inverseUpdate_secant
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The memoryless inverse BFGS matrix is the Gram matrix `Vᵀ V` plus the rank-one
secant correction `ρ s sᵀ`, where `ρ = (sᵀ y)⁻¹` and `V = 1 - ρ y sᵀ`. -/
theorem memorylessInverseUpdate_eq_gram (s y : EuclideanSpace ℝ (Fin n)) :
    memorylessInverseUpdate s y =
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s).transpose *
          (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
        (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
  rw [memorylessInverseUpdate_eq_product]
  simp [sub_eq_add_neg, Matrix.transpose_vecMulVec]

/-- The right rank-one factor `1 - ρ y sᵀ` acts on `x` by subtracting
`ρ * dotProduct s x` times `y`, for any real scalar `ρ`. -/
theorem rightFactor_mulVec (s y : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) (ρ : ℝ) :
    (1 - ρ • Matrix.vecMulVec y s).mulVec x = x - (ρ * dotProduct s x) • y := by
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, mul_smul]

/-- A nonzero vector in the kernel of the reciprocal-curvature right factor
`1 - (sᵀ y)⁻¹ y sᵀ` has nonzero coordinate pairing with `s`. -/
theorem rightFactor_dotProduct_ne_zero_of_mulVec_eq_zero (s y : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) (hx : x ≠ 0)
    (hVx : (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s).mulVec x = 0) :
    dotProduct s x ≠ 0 := by
  intro hsx
  rw [rightFactor_mulVec, hsx, mul_zero, zero_smul, sub_zero] at hVx
  exact hx hVx

/-- The memoryless inverse BFGS matrix is positive definite under positive curvature
`0 < dotProduct s y`. -/
theorem memorylessInverseUpdate_posDef (s y : EuclideanSpace ℝ (Fin n))
    (hsy : 0 < dotProduct s y) :
    (memorylessInverseUpdate s y).PosDef := by
  apply inverseUpdate_posDef 1 y s Matrix.PosDef.one
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

end

end BFGS
