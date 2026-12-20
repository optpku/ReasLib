/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Algebra.Group.RepeatedSquaring
public import ReasLib.Analysis.Matrix.GramOperator
public import ReasLib.Analysis.Matrix.PowerTrace
public import ReasLib.Analysis.Matrix.Schatten
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivatives of Schatten norm smoothing

The derivative of half the squared Schatten norm at a real symmetric
matrix with nonzero even trace power is a scaled Frobenius pairing
with the preceding matrix power. For a linear combination of symmetric
coefficient matrices and a dyadic trace exponent, repeated squaring
computes the two matrix powers needed for the value and gradient.
Each Euclidean gradient coordinate is a scaled trace pairing with the
corresponding coefficient matrix.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators RealSymmetricMatrixSpace

namespace RealSymmetricMatrixSpace

variable {m n : ℕ}

/-- The positive order `2^(k-1)` whose squared Schatten smoothing uses trace exponent `2^k`. -/
def dyadicSmoothingOrder (k : ℕ+) : ℕ+ :=
  Nat.toPNat (2 ^ k.natPred) (pow_pos (by decide : 0 < 2) _)

/-- Doubling the dyadic smoothing order gives the corresponding trace exponent. -/
theorem two_mul_dyadicSmoothingOrder (k : ℕ+) :
    2 * (dyadicSmoothingOrder k : ℕ) = 2 ^ (k : ℕ) := by
  have hk : k.natPred + 1 = (k : ℕ) := by
    change Nat.succ k.natPred = (k : ℕ)
    exact congrArg PNat.val (PNat.succPNat_natPred k)
  change 2 * 2 ^ k.natPred = 2 ^ (k : ℕ)
  rw [← hk, Nat.pow_succ, Nat.mul_comm]

private theorem one_div_dyadicSmoothingOrder (k : ℕ+) :
    1 / (dyadicSmoothingOrder k : ℝ) = (2 : ℝ) / (2 ^ (k : ℕ) : ℝ) := by
  have hp : (dyadicSmoothingOrder k : ℝ) ≠ 0 := by
    positivity
  have hk : (2 ^ (k : ℕ) : ℝ) = 2 * (dyadicSmoothingOrder k : ℝ) := by
    exact_mod_cast (two_mul_dyadicSmoothingOrder k).symm
  calc
    1 / (dyadicSmoothingOrder k : ℝ) = (2 : ℝ) / (2 * (dyadicSmoothingOrder k : ℝ)) := by
      field_simp [hp]
    _ = (2 : ℝ) / (2 ^ (k : ℕ) : ℝ) := by
      rw [hk]

/-- The dyadic smoothing of a symmetric coefficient sum is half its trace power
raised to the real exponent `2 / 2^k`. -/
theorem dyadicSmoothing_eq_tracePow
    (k : ℕ+) (A : Fin m → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (y : EuclideanSpace ℝ (Fin m)) :
    squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
      (coefficientMap A y) =
      (1 / 2 : ℝ) *
        Real.rpow
          (Matrix.trace ((coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) ^ (2 ^ (k : ℕ))))
          ((2 : ℝ) / (2 ^ (k : ℕ) : ℝ)) := by
  rw [squaredLpMatrixNormSmoothing_eq_half_rpow_powerTrace, powerTrace_def,
    two_mul_dyadicSmoothingOrder, one_div_dyadicSmoothingOrder]

/-- The dyadic smoothing of a symmetric coefficient sum is half the trace of the
first repeated-squaring output raised to `2 / 2^k`. -/
theorem dyadicSmoothing_eq_traceIterate
    (k : ℕ+) (A : Fin m → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (y : EuclideanSpace ℝ (Fin m)) :
    squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
      (coefficientMap A y) =
      (1 / 2 : ℝ) *
        Real.rpow
          (Matrix.trace (repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)))
          ((2 : ℝ) / (2 ^ (k : ℕ) : ℝ)) := by
  rw [dyadicSmoothing_eq_tracePow, repeatedSquaringX_eq_pow]

private theorem smoothingDerivativeCoefficient
    (p : ℕ+) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (htrace : π[2 * (p : ℕ)] X ≠ 0) :
    ((1 / 2 : ℝ) * ((1 / (p : ℝ)) * (π[2 * (p : ℕ)] X) ^ ((1 / (p : ℝ)) - 1))) *
        (2 * (p : ℕ) : ℕ) =
      2 * squaredLpMatrixNormSmoothing p X / π[2 * (p : ℕ)] X := by
  rw [Real.rpow_sub_one htrace, squaredLpMatrixNormSmoothing_eq_half_rpow_powerTrace,
    Real.rpow_eq_pow]
  push_cast
  have hp : (p : ℝ) ≠ 0 := by positivity
  field_simp [hp, htrace]

/-- At a symmetric matrix with nonzero even trace power, the derivative of squared
Schatten smoothing is the Frobenius pairing with `X^(2p-1)` scaled by twice the
smoothing value divided by the trace power. -/
theorem smoothing_hasFDerivAt
    (p : ℕ+) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (htrace : π[2 * (p : ℕ)] X ≠ 0) :
    HasFDerivAt (squaredLpMatrixNormSmoothing p)
      ((2 * squaredLpMatrixNormSmoothing p X / π[2 * (p : ℕ)] X) •
        InnerProductSpace.toDual ℝ _ (X ^ (2 * (p : ℕ) - 1))) X := by
  have horder : 1 ≤ 2 * (p : ℕ) := by
    have hp := p.pos
    omega
  have htraceDeriv := ((powerTrace_contDiff (n := n) _ horder).differentiable (by decide) X).hasFDerivAt
  have houter := (Real.hasDerivAt_rpow_const (p := 1 / (p : ℝ)) (Or.inl htrace)).const_mul
    (1 / 2 : ℝ)
  have hcomp := houter.comp_hasFDerivAt X htraceDeriv
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (1 / (p : ℝ))) ∘ π[2 * (p : ℕ)] =
      squaredLpMatrixNormSmoothing p (n := n) := by
    funext Y
    exact (squaredLpMatrixNormSmoothing_eq_half_rpow_powerTrace p Y).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext H
  rw [_root_.smul_apply, _root_.smul_apply,
    powerTrace_fderiv_eq_frobenius _ horder, InnerProductSpace.toDual_apply_apply,
    inner_eq_frobeniusInner, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    smoothingDerivativeCoefficient p X htrace]

private theorem dyadicPairing_eq_trace
    (X A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (k : ℕ) :
    ⟪X ^ (2 ^ k - 1), A⟫_F =
      Matrix.trace (repeatedSquaringY (X : Matrix (Fin n) (Fin n) ℝ) k *
        (A : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [frobeniusInner_eq_trace_mul, coe_pow, repeatedSquaringY_eq_pow_pred, Matrix.trace_mul_comm]

private theorem dyadicPullback_apply_basis
    (A : Fin m → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (c : ℝ) (i : Fin m) :
    ((c • InnerProductSpace.toDual ℝ _ (coefficientMap A y ^ (2 ^ k - 1))) ∘L
        (coefficientMap A).toContinuousLinearMap)
      (EuclideanSpace.basisFun (Fin m) ℝ i) =
      c * Matrix.trace
        (repeatedSquaringY (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) k *
          (A i : Matrix (Fin n) (Fin n) ℝ)) := by
  have hbasis : (coefficientMap A).toContinuousLinearMap (EuclideanSpace.basisFun (Fin m) ℝ i) =
      A i := by
    change coefficientMap A (EuclideanSpace.basisFun (Fin m) ℝ i) = A i
    simp [coefficientMap_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rw [ContinuousLinearMap.comp_apply, hbasis, _root_.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_eq_frobeniusInner, dyadicPairing_eq_trace]

private theorem dyadicPullback_eq_toDual
    (A : Fin m → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) (c : ℝ) :
    (c • InnerProductSpace.toDual ℝ _ (coefficientMap A y ^ (2 ^ k - 1))) ∘L
        (coefficientMap A).toContinuousLinearMap =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        ((EuclideanSpace.equiv (Fin m) ℝ).symm <| fun i : Fin m ↦
          c * Matrix.trace
            (repeatedSquaringY (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) k *
              (A i : Matrix (Fin n) (Fin n) ℝ))) := by
  -- Continuous linear functionals agree when they agree on the standard basis.
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
    dyadicPullback_apply_basis, InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm, EuclideanSpace.basisFun_inner]
  rfl

/-- When the trace of the first repeated-squaring output is nonzero, the Euclidean
gradient of dyadic smoothing has coordinates given by the trace of the second
output times each coefficient matrix, scaled by twice the smoothing value
divided by the trace of the first output. -/
theorem dyadicSmoothing_hasGradientAt
    (k : ℕ+) (A : Fin m → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (y : EuclideanSpace ℝ (Fin m))
    (htrace :
      Matrix.trace (repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)) ≠ 0) :
    HasGradientAt
      (fun y' ↦
        squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
          (coefficientMap A y'))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm <| fun i : Fin m ↦
        ((2 : ℝ) *
            squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
              (coefficientMap A y) /
            Matrix.trace
              (repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ))) *
          Matrix.trace
              (repeatedSquaringY (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) *
              (A i : Matrix (Fin n) (Fin n) ℝ)))
      y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have htracePower : π[2 * (dyadicSmoothingOrder k : ℕ)] (coefficientMap A y) ≠ 0 := by
    rwa [powerTrace_def, two_mul_dyadicSmoothingOrder, ← repeatedSquaringX_eq_pow]
  have h := smoothing_hasFDerivAt (dyadicSmoothingOrder k) (coefficientMap A y) htracePower
  rw [powerTrace_def, two_mul_dyadicSmoothingOrder, ← repeatedSquaringX_eq_pow] at h
  have hpull := h.comp y ((coefficientMap A).toContinuousLinearMap.hasFDerivAt (x := y))
  rw [dyadicPullback_eq_toDual] at hpull
  exact hpull

end RealSymmetricMatrixSpace
