/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.VectorNorm
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coordinate formulas for finite-dimensional ℓᵖ norms

The norms are obtained by transporting real coordinate vectors to
`WithLp`. For finite `p ≥ 1` the norm is the `p`th root of the sum
of the `p`th powers of the absolute coordinates. The module gives the
sum, Euclidean, and supremum formulas for `p = 1`, `p = 2`, and
`p = ∞`, as well as comparisons between those three norms with
dimension-dependent constants.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

@[expose] public section

open scoped BigOperators

variable {n : ℕ}

/-- The `ℓ^p` norm on `ℝ^n` for `1 ≤ p`, implemented via the canonical `PiLp` norm on
functions `Fin n → ℝ`. -/
noncomputable def lpNorm (p : ENNReal) [Fact (1 ≤ p)] : (Fin n → ℝ) → ℝ :=
  fun x ↦ ‖WithLp.toLp p x‖

/-- For `0 < p.toReal`, the `ℓ^p` norm is given by the usual finite-sum formula. -/
theorem lpNorm_eq_sum (p : ENNReal) [Fact (1 ≤ p)] (hp : 0 < p.toReal) (x : Fin n → ℝ) :
    lpNorm p x = (∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  -- Transport the canonical `PiLp` formula back to functions on `Fin n`.
  simpa [lpNorm, Real.norm_eq_abs] using PiLp.norm_eq_sum hp (WithLp.toLp p x)

/-- For `1 ≤ p`, the `ℓ^p` norm is a vector norm on `ℝ^n`. -/
instance lpNorm_isVectorNorm (p : ENNReal) [Fact (1 ≤ p)] :
    IsVectorNorm (fun x : Fin n → ℝ ↦ lpNorm p x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    -- Nonnegativity is inherited from the ambient `PiLp` norm.
    simp [lpNorm]
  · intro x
    -- Zero detection combines `norm_eq_zero` with injectivity of `WithLp.toLp`.
    rw [lpNorm]
    exact
      ((norm_eq_zero : ‖WithLp.toLp p x‖ = 0 ↔ WithLp.toLp p x = 0).trans
        (WithLp.toLp_eq_zero (p := p) (x := x)))
  · intro a x
    -- Absolute homogeneity is the scalar rule for the ambient norm.
    simpa only [lpNorm, WithLp.toLp_smul, Real.norm_eq_abs] using
      (norm_smul a (WithLp.toLp p x))
  · intro x y
    -- The triangle inequality is the ambient norm triangle inequality.
    simpa only [lpNorm, WithLp.toLp_add] using
      (norm_add_le (WithLp.toLp p x) (WithLp.toLp p y))

/-- The `ℓ^∞` norm on `ℝ^n`. -/
noncomputable def linftyNorm : (Fin n → ℝ) → ℝ :=
  lpNorm (⊤ : ENNReal)

/-- The `ℓ^1` norm on `ℝ^n`. -/
noncomputable def l1Norm : (Fin n → ℝ) → ℝ :=
  lpNorm (1 : ENNReal)

/-- The `ℓ^2` norm on `ℝ^n`. -/
noncomputable def l2Norm : (Fin n → ℝ) → ℝ :=
  lpNorm (2 : ENNReal)

/-- The `ℓ^∞` norm is the supremum of the coordinatewise absolute values. -/
theorem linftyNorm_eq_iSup_abs (x : Fin n → ℝ) :
    linftyNorm x = ⨆ i : Fin n, |x i| := by
  -- Transport the canonical `PiLp` `iSup` formula back to coordinates.
  simpa [linftyNorm, lpNorm, Real.norm_eq_abs] using
    (PiLp.norm_eq_ciSup (WithLp.toLp (⊤ : ENNReal) x))

/-- For `n ≥ 1`, the `ℓ^∞` norm is the maximum of the coordinatewise absolute values. -/
theorem linftyNorm_eq_finset_sup'_abs [Nonempty (Fin n)] (x : Fin n → ℝ) :
    linftyNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  -- Rewrite the `PiLp` supremum formula as a finite maximum on `Fin n`.
  rw [Finset.sup'_univ_eq_ciSup]
  exact linftyNorm_eq_iSup_abs x

/-- The `ℓ^∞` norm is a vector norm on `ℝ^n`. -/
instance linftyNorm_isVectorNorm : IsVectorNorm (fun x : Fin n → ℝ ↦ linftyNorm x) := by
  -- Specialize the general `ℓ^p` norm theorem to `p = ∞`.
  simpa [linftyNorm] using (lpNorm_isVectorNorm (p := (⊤ : ENNReal)))

/-- The `ℓ^1` norm is the sum of the coordinatewise absolute values. -/
theorem l1Norm_eq_sum_abs (x : Fin n → ℝ) :
    l1Norm x = ∑ i : Fin n, |x i| := by
  -- Use the specialized `PiLp` formula for `p = 1`.
  simpa [l1Norm, lpNorm, Real.norm_eq_abs] using
    (PiLp.norm_eq_of_L1 (WithLp.toLp (1 : ENNReal) x))

/-- The `ℓ^1` norm is a vector norm on `ℝ^n`. -/
instance l1Norm_isVectorNorm : IsVectorNorm (fun x : Fin n → ℝ ↦ l1Norm x) := by
  -- Specialize the general `ℓ^p` norm theorem to `p = 1`.
  simpa [l1Norm] using (lpNorm_isVectorNorm (p := (1 : ENNReal)))

/-- The `ℓ^2` norm is the square root of the sum of the squared absolute values. -/
theorem l2Norm_eq_sqrt_sum_sq (x : Fin n → ℝ) :
    l2Norm x = Real.sqrt (∑ i : Fin n, |x i| ^ (2 : ℕ)) := by
  -- Use the specialized `PiLp` formula for `p = 2`.
  simpa [l2Norm, lpNorm, Real.norm_eq_abs] using
    (PiLp.norm_eq_of_L2 (WithLp.toLp (2 : ENNReal) x))

/-- The `ℓ^2` norm is a vector norm on `ℝ^n`. -/
instance l2Norm_isVectorNorm : IsVectorNorm (fun x : Fin n → ℝ ↦ l2Norm x) := by
  -- Specialize the general `ℓ^p` norm theorem to `p = 2`.
  simpa [l2Norm] using (lpNorm_isVectorNorm (p := (2 : ENNReal)))

section

/-- The Euclidean norm of a real coordinate vector is bounded by its absolute sum. -/
theorem vectorTwoNorm_le_vectorOneNorm {n : ℕ} (x : Fin n → ℝ) :
    (l2Norm x) ≤ (l1Norm x) := by
  -- Compare the squared `ℓ₂` and `ℓ₁` formulas and then take square roots.
  rw [l2Norm_eq_sqrt_sum_sq, l1Norm_eq_sum_abs]
  refine Real.sqrt_le_iff.mpr ?_
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  · have hsq : (∑ i : Fin n, |x i| ^ 2) ≤ (∑ i : Fin n, |x i|) ^ 2 := by
      -- The square of a nonnegative sum dominates the sum of squares.
      simpa [pow_two] using
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin n ↦ |x i|)
          (fun i _ ↦ abs_nonneg (x i)) : _)
    simpa [pow_two] using hsq

/-- The absolute sum of a real coordinate vector is bounded by its Euclidean norm times
the square root of the dimension. -/
theorem vectorOneNorm_le_sqrt_mul_vectorTwoNorm {n : ℕ} (x : Fin n → ℝ) :
    (l1Norm x) ≤ Real.sqrt (n : ℝ) * (l2Norm x) := by
  -- Apply Cauchy-Schwarz to the absolute-value vector against the all-ones vector.
  rw [l1Norm_eq_sum_abs, l2Norm_eq_sqrt_sum_sq]
  calc
    ∑ i : Fin n, |x i| = ∑ i : Fin n, |x i| * 1 := by simp
    _ ≤ Real.sqrt (∑ i : Fin n, |x i| ^ 2) * Real.sqrt (∑ i : Fin n, (1 : ℝ) ^ 2) := by
      simpa using
        Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ) (f := fun i : Fin n ↦ |x i|)
          (g := fun _ : Fin n ↦ (1 : ℝ))
    _ = Real.sqrt (∑ i : Fin n, |x i| ^ 2) * Real.sqrt (n : ℝ) := by simp
    _ = Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, |x i| ^ 2) := by ring

/-- The supremum of the absolute coordinates is bounded by the Euclidean norm. -/
theorem vectorInfNorm_le_vectorTwoNorm {n : ℕ} (x : Fin n → ℝ) :
    (linftyNorm x) ≤ (l2Norm x) := by
  -- Each coordinate is bounded by the `ℓ₂` norm; take the supremum over coordinates.
  rw [linftyNorm_eq_iSup_abs]
  refine Real.iSup_le ?_ (l2Norm_isVectorNorm.nonneg x)
  intro i
  simpa [l2Norm, lpNorm, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x := WithLp.toLp (2 : ENNReal) x) i)

/-- The Euclidean norm is bounded by the coordinate supremum norm times the square root
of the dimension. -/
theorem vectorTwoNorm_le_sqrt_mul_vectorInfNorm {n : ℕ} (x : Fin n → ℝ) :
    (l2Norm x) ≤ Real.sqrt (n : ℝ) * (linftyNorm x) := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hy :
      ‖y‖ ≤
        Real.sqrt (Fintype.card (Fin n)) *
          ⨆ i : Fin n, ‖inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i) y‖ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_le_card_mul_iSup_norm_inner y
  -- The standard orthonormal basis identifies the coordinate sup with `(linftyNorm x)`.
  simpa [y, l2Norm, lpNorm, linftyNorm_eq_iSup_abs, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left] using hy

/-- The coordinate supremum norm is bounded by the absolute sum. -/
theorem vectorInfNorm_le_vectorOneNorm {n : ℕ} (x : Fin n → ℝ) :
    (linftyNorm x) ≤ (l1Norm x) := by
  -- Route through the already-proved `ℓ∞ ≤ ℓ₂ ≤ ℓ₁` chain.
  exact (vectorInfNorm_le_vectorTwoNorm x).trans (vectorTwoNorm_le_vectorOneNorm x)

/-- The absolute sum of a real coordinate vector is bounded by its coordinate supremum
norm times the dimension. -/
theorem vectorOneNorm_le_nat_mul_vectorInfNorm {n : ℕ} (x : Fin n → ℝ) :
    (l1Norm x) ≤ (n : ℝ) * (linftyNorm x) := by
  -- The `ℓ₁` norm is the sum of coordinate norms, each bounded by `(linftyNorm x)`.
  rw [l1Norm_eq_sum_abs]
  simpa [linftyNorm, lpNorm] using (Pi.sum_norm_apply_le_norm x)

end
