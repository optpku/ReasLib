/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.SelfScaling
public import ReasLib.Optimization.QuasiNewton.InverseUpdateLaws
public import ReasLib.Optimization.QuasiNewton.Huang
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Broyden inverse updates as Huang updates

The affine combination of DFP and BFGS preserves their common inverse
secant equation and preserves symmetry for symmetric input. With both
secant denominators nonzero, explicit coefficients in the two-vector
Huang formula realize the Broyden family at generalized secant parameter
one.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section
namespace Broyden
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- An affine combination of the DFP and BFGS updates satisfies their common secant equation. -/
theorem inverseUpdate_satisfiesSecant (H : MatrixN) (s y : Point) (φ : ℝ)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    satisfiesQuasiNewtonEquation (inverseUpdate H s y φ).toEuclideanLin y s := by
  apply satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mpr
  have hD := satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp
    (dfpInverseUpdate_satisfiesQuasiNewtonEquation H s y hsy hyHy)
  have hB := satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp
    (bfgsInverseUpdate_satisfiesQuasiNewtonEquation H s y hsy)
  rw [inverseUpdate, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hD, hB]
  ext i
  simp
  ring

/-- Interpolation preserves the symmetry of both endpoint updates. -/
theorem inverseUpdate_isSymm {H : MatrixN} (hH : H.IsSymm) (s y : Point) (φ : ℝ) :
    (inverseUpdate H s y φ).IsSymm :=
  ((dfpInverseUpdate_isSymm hH s y).smul (1 - φ)).add ((bfgsInverseUpdate_isSymm hH s y).smul φ)

/-- Coefficients realizing the Broyden family in the two-vector Huang formula. -/
lemma inverseUpdate_eq_huangUpdate
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Matrix.IsSymm H) (s y : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    inverseUpdate H s y φ =
      QuasiNewton.Huang.update H s y
        ((dotProduct s y)⁻¹ + φ * dotProduct y (H.mulVec y) / (dotProduct s y) ^ 2)
        (-φ / dotProduct s y)
        (-φ / dotProduct s y)
        ((φ - 1) / dotProduct y (H.mulVec y)) := by
  -- Normalize the Broyden and Huang owners to the same `s`/`H y` outer-product basis.
  rw [inverseUpdate, bfgsInverseUpdate_eq_inverseUpdate, BFGS.inverseUpdate_eq_residualForm H s y hH,
    QuasiNewton.Huang.update_eq_of_isSymm hH, dfpInverseUpdate]
  -- Expand the residual `s - H y` and compare the resulting coefficients entrywise.
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg,
    div_eq_mul_inv, dotProduct_comm]
  field_simp [hsy, hyHy]
  ring_nf

/-- Helper for Exercise 5.7: the Exercise 5.7 Huang `u`-vector has
`dotProduct (QuasiNewton.Huang.aux ...) y = 1`. -/
private lemma huangUpdateU_dotProduct_eq_one_for_broydenClass
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Matrix.IsSymm H) (s y : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hsy : dotProduct s y ≠ 0) :
    dotProduct
        (QuasiNewton.Huang.aux
          ((dotProduct s y)⁻¹ + φ * dotProduct y (H.mulVec y) / (dotProduct s y) ^ 2)
          (-φ / dotProduct s y) H s y)
        y = 1 := by
  -- Expand `u` and use symmetry to replace `Hᵀ y` by `H y`.
  rw [QuasiNewton.Huang.aux_eq]
  -- The chosen coefficients are designed so the two normalized pairings cancel to `1`.
  simp [hH.eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_add, dotProduct_smul,
    dotProduct_comm, div_eq_mul_inv]
  field_simp [hsy]
  ring_nf

/-- Helper for Exercise 5.7: the Exercise 5.7 Huang `v`-vector has
`dotProduct (QuasiNewton.Huang.aux ...) y = -1`. -/
private lemma huangUpdateV_dotProduct_eq_neg_one_for_broydenClass
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Matrix.IsSymm H) (s y : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    dotProduct
        (QuasiNewton.Huang.aux
          (-φ / dotProduct s y)
          ((φ - 1) / dotProduct y (H.mulVec y)) H s y)
        y = -1 := by
  -- Expand `v` and rewrite the transpose action with the symmetry of `H`.
  rw [QuasiNewton.Huang.aux_eq]
  -- The chosen coefficients force the two scalar pairings to combine to `-1`.
  simp [hH.eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_add, dotProduct_smul,
    dotProduct_comm, div_eq_mul_inv]
  field_simp [hsy, hyHy]
  ring_nf

/-- Chapter05 Exercise 5.7: every symmetric inverse-Hessian Broyden-class update with the
ordinary secant denominators `dotProduct s y ≠ 0` and `dotProduct y (H.mulVec y) ≠ 0` is a
Huang update with generalized secant parameter `ρ = 1`. -/
theorem inverseUpdate_isHuangUpdate
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Matrix.IsSymm H) (s y : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    QuasiNewton.Huang.IsUpdate H (inverseUpdate H s y φ) s y 1 := by
  -- Rewrite the Broyden owner to the Huang normal form supplied by the explicit coefficients.
  rw [inverseUpdate_eq_huangUpdate hH s y φ hsy hyHy]
  -- The Huang witnesses are now certified by the two scalar auxiliary-vector identities.
  exact QuasiNewton.Huang.isUpdate_update H s y
    ((dotProduct s y)⁻¹ + φ * dotProduct y (H.mulVec y) / (dotProduct s y) ^ 2)
    (-φ / dotProduct s y)
    (-φ / dotProduct s y)
    ((φ - 1) / dotProduct y (H.mulVec y))
    1
    (huangUpdateU_dotProduct_eq_one_for_broydenClass hH s y φ hsy)
    (huangUpdateV_dotProduct_eq_neg_one_for_broydenClass hH s y φ hsy hyHy)

end Broyden
