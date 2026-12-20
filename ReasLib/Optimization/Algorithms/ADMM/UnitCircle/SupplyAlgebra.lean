/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PosSemidef.LowerBound
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol

/-!
# Quadratic forms of the ADMM supply symbol

Taking the Hermitian part preserves the real quadratic form on a
two-coordinate Fourier state. The supply symbol therefore evaluates to the
negative sum of the two lag-weighted normal–point pairings minus the weighted
squared delay residual. A positive-semidefinite lower bound on the matrix
gives a scalar lower bound proportional to the squared state norm.
-/

@[expose] public section

namespace ADMM.UnitCircle.Fourier

open scoped BigOperators ComplexConjugate ComplexOrder

noncomputable section

/-- The real part of the Hermitian quadratic evaluation of a complex matrix on a
two-coordinate Fourier state. -/
def quadratic (M : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 → ℂ) : ℝ :=
  (star s ⬝ᵥ M.mulVec s).re

/-- Taking the Hermitian part preserves the real quadratic evaluation on each state. -/
theorem quadratic_hermitianPart (M : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 → ℂ) :
    quadratic (hermitianPart M) s = quadratic M s := by
  simp [quadratic, hermitianPart, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Pi.star_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im]
  ring

/-- The raw symbol represents precisely the two normal/output pairings. -/
theorem rawSupplySymbol_quadratic {ℓ : ℕ} (c : LagWeights ℓ)
    (α γ : ℝ) (z : ℂ) (s : Fin 2 → ℂ) :
    quadratic (rawSupplySymbol c α γ z) s =
      ∑ b : Fin 2, (conj (normalRow α γ z b ⬝ᵥ s) *
        lagMultiplier c α z b * (pointRow α z b ⬝ᵥ s)).re := by
  simp only [quadratic, rawSupplySymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, map_add, map_mul]
  rw [← Complex.add_re]
  congr 1
  ring

/-- At each frequency, the discounted supply symbol evaluates on any state to the negative
sum of the two normal/output pairings minus the weighted squared delay residual. -/
theorem supplySymbol_quadratic {ℓ : ℕ} (c : LagWeights ℓ)
    (α γ : ℝ) (z : ℂ) (s : Fin 2 → ℂ) :
    quadratic (supplySymbol c α γ z) s =
      -(∑ b : Fin 2, (conj (normalRow α γ z b ⬝ᵥ s) *
        lagMultiplier c α z b * (pointRow α z b ⬝ᵥ s)).re) -
        c.epsilon * Complex.normSq (delaySymbol α z * s 1) := by
  have hraw := rawSupplySymbol_quadratic c α γ z s
  have hherm := quadratic_hermitianPart (rawSupplySymbol c α γ z) s
  have hsplit : quadratic (supplySymbol c α γ z) s =
      -quadratic (hermitianPart (rawSupplySymbol c α γ z)) s -
        c.epsilon * Complex.normSq (delaySymbol α z * s 1) := by
    simp [quadratic, supplySymbol, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      residualCoordinateMatrix, Matrix.diagonal_apply, Pi.star_apply, smul_eq_mul,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [hsplit, hherm, hraw]

/-- A positive-semidefinite matrix lower bound implies its scalar quadratic estimate. -/
theorem quadratic_lower_bound {M : Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ}
    (hM : (M - (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (s : Fin 2 → ℂ) :
    a * (Complex.normSq (s 0) + Complex.normSq (s 1)) ≤ quadratic M s := by
  simpa only [quadratic, Fin.sum_univ_two] using
    Matrix.re_dotProduct_mulVec_ge_of_posSemidef_sub_smul_one hM s

end

end ADMM.UnitCircle.Fourier
