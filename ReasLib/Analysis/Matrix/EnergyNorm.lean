/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Matrix.SpectrumExtrema
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Normed.Lp.CoordinateNorm
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Spectral bounds for matrix energy norms

The energy norm of a real positive-definite matrix is the square root
of its quadratic form. It lies between the Euclidean norm multiplied
by the square roots of the infimum and supremum of the real spectrum,
respectively. For a nonempty index type these spectral endpoints are
the least and greatest eigenvalues.

The coordinate version gives the same lower and upper bounds for
the ellipsoid norm using attained extreme eigenvalues.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006),
  Chapter 1.
-/

public section

open scoped Matrix.Energy

namespace Matrix

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The energy norm induced by a positive-definite real matrix is bounded below by
the Euclidean norm scaled by the square root of the infimum of the real spectrum.
For a nonempty index type, this infimum is the smallest eigenvalue. -/
theorem energyNorm_lowerBound (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    Real.sqrt (sInf (spectrum ℝ A)) * ‖f‖ ≤ ‖f‖_[A, hA] := by
  classical
  obtain hempty | hnonempty := isEmpty_or_nonempty n
  · -- In the empty-index case every vector is zero, so both norms vanish.
    have hf : f = 0 := by
      apply PiLp.ext
      intro i
      exact (hempty.false i).elim
    subst hf
    have hzero : ‖(0 : EuclideanSpace ℝ n)‖_[A, hA] = 0 := by
      rw [Matrix.energyNorm_eq_sqrt_energyInner, Matrix.energyInner_eq]
      simp
    simp [hzero]
  · -- In the nonempty case, compare squares using the positive-semidefinite spectral shift.
    have hsinf_nonneg : 0 ≤ sInf (spectrum ℝ A) :=
      @Matrix.spectralInf_nonneg_of_posDef n _ _ hnonempty A hA
    have hinner_nonneg : 0 ≤ inner ℝ (A.toEuclideanLin f) f :=
      Matrix.inner_toEuclideanLin_nonneg_of_posSemidef _ hA.posSemidef f
    have hquadratic :
        sInf (spectrum ℝ A) * ‖f‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin f) f :=
      by
        simpa [Matrix.lambdaMin_eq_sInf_spectrum] using
          @Matrix.lambdaMin_mul_normSq_le_inner_toEuclideanLin n _ _ hnonempty A hA f
    have hnorm_sq :
        ‖f‖_[A, hA] ^ 2 = inner ℝ (A.toEuclideanLin f) f := by
      -- Rewrite the energy norm squared as the quadratic form defined by `A`.
      rw [Matrix.energyNorm_eq_sqrt_energyInner, Matrix.energyInner_eq, Real.sq_sqrt hinner_nonneg]
    have henergy_nonneg : 0 ≤ ‖f‖_[A, hA] := by
      rw [Matrix.energyNorm_eq_sqrt_energyInner]
      exact Real.sqrt_nonneg _
    have hsq :
        (Real.sqrt (sInf (spectrum ℝ A)) * ‖f‖) ^ 2 ≤ ‖f‖_[A, hA] ^ 2 := by
      calc
        (Real.sqrt (sInf (spectrum ℝ A)) * ‖f‖) ^ 2
            = (Real.sqrt (sInf (spectrum ℝ A))) ^ 2 * ‖f‖ ^ 2 := by ring
        _ = sInf (spectrum ℝ A) * ‖f‖ ^ 2 := by rw [Real.sq_sqrt hsinf_nonneg]
        _ ≤ inner ℝ (A.toEuclideanLin f) f := hquadratic
        _ = ‖f‖_[A, hA] ^ 2 := hnorm_sq.symm
    exact (sq_le_sq₀
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      henergy_nonneg).mp hsq

/-- The energy norm induced by a positive-definite real matrix is bounded above by
the Euclidean norm scaled by the square root of the supremum of the real spectrum.
For a nonempty index type, this supremum is the largest eigenvalue. -/
theorem energyNorm_upperBound (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    ‖f‖_[A, hA] ≤ Real.sqrt (sSup (spectrum ℝ A)) * ‖f‖ := by
  classical
  obtain hempty | hnonempty := isEmpty_or_nonempty n
  · -- In the empty-index case every vector is zero, so both norms vanish.
    have hf : f = 0 := by
      apply PiLp.ext
      intro i
      exact (hempty.false i).elim
    subst hf
    have hzero : ‖(0 : EuclideanSpace ℝ n)‖_[A, hA] = 0 := by
      rw [Matrix.energyNorm_eq_sqrt_energyInner, Matrix.energyInner_eq]
      simp
    simp [hzero]
  · -- In the nonempty case, compare squares using the positive-semidefinite upper shift.
    have hsup_nonneg : 0 ≤ sSup (spectrum ℝ A) :=
      @Matrix.spectralSup_nonneg_of_posDef n _ _ hnonempty A hA
    have hinner_nonneg : 0 ≤ inner ℝ (A.toEuclideanLin f) f :=
      Matrix.inner_toEuclideanLin_nonneg_of_posSemidef _ hA.posSemidef f
    have hquadratic :
        inner ℝ (A.toEuclideanLin f) f ≤ sSup (spectrum ℝ A) * ‖f‖ ^ 2 :=
      by
        simpa [Matrix.lambdaMax_eq_sSup_spectrum] using
          @Matrix.inner_toEuclideanLin_le_lambdaMax_mul_normSq n _ _ hnonempty A hA f
    have hnorm_sq :
        ‖f‖_[A, hA] ^ 2 = inner ℝ (A.toEuclideanLin f) f := by
      -- Rewrite the energy norm squared as the quadratic form defined by `A`.
      rw [Matrix.energyNorm_eq_sqrt_energyInner, Matrix.energyInner_eq, Real.sq_sqrt hinner_nonneg]
    have henergy_nonneg : 0 ≤ ‖f‖_[A, hA] := by
      rw [Matrix.energyNorm_eq_sqrt_energyInner]
      exact Real.sqrt_nonneg _
    have hsq :
        ‖f‖_[A, hA] ^ 2 ≤ (Real.sqrt (sSup (spectrum ℝ A)) * ‖f‖) ^ 2 := by
      calc
        ‖f‖_[A, hA] ^ 2 = inner ℝ (A.toEuclideanLin f) f := hnorm_sq
        _ ≤ sSup (spectrum ℝ A) * ‖f‖ ^ 2 := hquadratic
        _ = (Real.sqrt (sSup (spectrum ℝ A))) ^ 2 * ‖f‖ ^ 2 := by
              rw [Real.sq_sqrt hsup_nonneg]
        _ = (Real.sqrt (sSup (spectrum ℝ A)) * ‖f‖) ^ 2 := by ring
    exact (sq_le_sq₀
      henergy_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- For a positive-definite real matrix, the energy norm is bounded below and
above by the Euclidean norm scaled by the square roots of the infimum and
supremum of the real spectrum, respectively. For a nonempty index type, these
extrema are the smallest and largest eigenvalues. -/
theorem energyNorm_spectral_bounds (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    Real.sqrt (sInf (spectrum ℝ A)) * ‖f‖ ≤ ‖f‖_[A, hA] ∧
      ‖f‖_[A, hA] ≤ Real.sqrt (sSup (spectrum ℝ A)) * ‖f‖ := by
  exact ⟨A.energyNorm_lowerBound hA f, A.energyNorm_upperBound hA f⟩

end Matrix

open Matrix
open scoped Matrix

/-- The Euclidean quadratic form with the matrix action in the first slot equals
the coordinate quadratic form. -/
private theorem Matrix.toEuclideanLin_inner_self_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    inner ℝ (A.toEuclideanLin (WithLp.toLp 2 x)) (WithLp.toLp 2 x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [real_inner_comm]
  exact Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec A (WithLp.toLp 2 x)

/-- For a positive-definite real matrix with an attained least eigenvalue, its coordinate
ellipsoid norm is bounded below by the Euclidean norm scaled by the square root of that eigenvalue. -/
theorem sqrt_lambdaMin_mul_vectorTwoNorm_le_matrixInducedVectorNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range (hA.isHermitian.eigenvalues)) lambdaMin)
    (x : Fin n → ℝ) :
    Real.sqrt lambdaMin * (l2Norm x) ≤
      ellipsoidNorm A x := by
  by_cases hx : x = 0
  · -- The zero vector makes both norm sides vanish.
    subst hx
    simp [ellipsoidNorm, l2Norm, lpNorm]
  · have hux : WithLp.toLp (2 : ENNReal) x ≠ 0 := by
      -- The nonzero coordinate vector stays nonzero in the Euclidean `WithLp 2` model.
      exact fun h => hx ((WithLp.toLp_eq_zero (p := (2 : ENNReal)) (x := x)).1 h)
    have hRay :=
      leastPosDefEigenvalue_le_euclideanRayleighQuotient A hA lambdaMin hLambdaMin
        (WithLp.toLp (2 : ENNReal) x) hux
    rw [Matrix.toEuclideanLin_inner_self_eq_dotProduct] at hRay
    rcases hLambdaMin.1 with ⟨i, hi⟩
    have hlambda_pos : 0 < lambdaMin := by
      -- The least positive-definite eigenvalue is still positive.
      rw [← hi]
      exact hA.eigenvalues_pos i
    have hxnorm_pos : 0 < (l2Norm x) := by
      have hxnorm_ne : (l2Norm x) ≠ 0 := by
        exact fun h => hx ((l2Norm_isVectorNorm.eq_zero_iff x).1 h)
      exact lt_of_le_of_ne (l2Norm_isVectorNorm.nonneg x) (Ne.symm hxnorm_ne)
    have hquad : lambdaMin * (l2Norm x) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
      -- Clear the positive denominator of the Rayleigh quotient inequality.
      exact (le_div_iff₀ (pow_pos hxnorm_pos 2)).mp hRay
    have hq_nonneg : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      exact le_trans (mul_nonneg hlambda_pos.le (sq_nonneg (l2Norm x))) hquad
    rw [ellipsoidNorm_eq_sqrt_dotProduct_mulVec]
    refine
      (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_isVectorNorm.nonneg x))
        (Real.sqrt_nonneg _)).1 ?_
    calc
      (Real.sqrt lambdaMin * (l2Norm x)) ^ 2 = lambdaMin * (l2Norm x) ^ 2 := by
        -- Square the left side once and rewrite `sqrt lambdaMin`.
        rw [mul_pow, Real.sq_sqrt hlambda_pos.le]
      _ ≤ x ⬝ᵥ (A *ᵥ x) := hquad
      _ = (Real.sqrt (x ⬝ᵥ (A *ᵥ x))) ^ 2 := by
        symm
        exact Real.sq_sqrt hq_nonneg

/-- For a positive-definite real matrix with an attained greatest eigenvalue, its coordinate
ellipsoid norm is bounded above by the Euclidean norm scaled by the square root of that eigenvalue. -/
theorem matrixInducedVectorNorm_le_sqrt_lambdaMax_mul_vectorTwoNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range (hA.isHermitian.eigenvalues)) lambdaMax)
    (x : Fin n → ℝ) :
    ellipsoidNorm A x ≤
      Real.sqrt lambdaMax * (l2Norm x) := by
  by_cases hx : x = 0
  · -- The zero vector makes both norm sides vanish.
    subst hx
    simp [ellipsoidNorm, l2Norm, lpNorm]
  · have hux : WithLp.toLp (2 : ENNReal) x ≠ 0 := by
      -- The nonzero coordinate vector stays nonzero in the Euclidean `WithLp 2` model.
      exact fun h => hx ((WithLp.toLp_eq_zero (p := (2 : ENNReal)) (x := x)).1 h)
    have hRay :=
      Matrix.rayleighQuotient_le_greatestPosDefEigenvalue A hA lambdaMax hLambdaMax
        (WithLp.toLp (2 : ENNReal) x) hux
    rw [Matrix.toEuclideanLin_inner_self_eq_dotProduct] at hRay
    rcases hLambdaMax.1 with ⟨i, hi⟩
    have hlambda_pos : 0 < lambdaMax := by
      -- The greatest positive-definite eigenvalue is still positive.
      rw [← hi]
      exact hA.eigenvalues_pos i
    have hxnorm_pos : 0 < (l2Norm x) := by
      have hxnorm_ne : (l2Norm x) ≠ 0 := by
        exact fun h => hx ((l2Norm_isVectorNorm.eq_zero_iff x).1 h)
      exact lt_of_le_of_ne (l2Norm_isVectorNorm.nonneg x) (Ne.symm hxnorm_ne)
    have hquad : x ⬝ᵥ (A *ᵥ x) ≤ lambdaMax * (l2Norm x) ^ 2 := by
      -- Clear the positive denominator of the Rayleigh quotient inequality.
      exact (div_le_iff₀ (pow_pos hxnorm_pos 2)).mp hRay
    have hq_nonneg : 0 ≤ x ⬝ᵥ (A *ᵥ x) := (hA.dotProduct_mulVec_pos hx).le
    rw [ellipsoidNorm_eq_sqrt_dotProduct_mulVec]
    refine
      (sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_isVectorNorm.nonneg x))).1 ?_
    calc
      (Real.sqrt (x ⬝ᵥ (A *ᵥ x))) ^ 2 = x ⬝ᵥ (A *ᵥ x) := by
        -- Square the ellipsoid-norm side once.
        exact Real.sq_sqrt hq_nonneg
      _ ≤ lambdaMax * (l2Norm x) ^ 2 := hquad
      _ = (Real.sqrt lambdaMax * (l2Norm x)) ^ 2 := by
        -- Square the right side once and rewrite `sqrt lambdaMax`.
        rw [mul_pow, Real.sq_sqrt hlambda_pos.le]
