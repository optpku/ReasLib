/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.RadialExpansion
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol

/-!
# Radial expansions of the ADMM supply symbol

At discount one, the delay and multiplier admit exact radial divided
differences. Sums, products and conjugation extend these expansions to the
point and normal rows, finite lag multipliers, and the entries of the raw
and Hermitian supply matrices. The divided differences are jointly
continuous in the discount and complex argument wherever the argument is
nonzero.
-/

@[expose] public section

open Complex (RadialExpansion)

namespace ADMM.UnitCircle

/-- The discounted delay `1 - α z⁻¹` has a radial expansion about `α = 1`. -/
noncomputable def delaySymbol_radialExpansion :
    RadialExpansion delaySymbol := by
  exact (RadialExpansion.const 1).sub (RadialExpansion.discount.mul RadialExpansion.inv)

/-- For every real `γ`, the multiplier `1 + (γ - 1) α z⁻¹` has a radial expansion. -/
noncomputable def multiplierSymbol_radialExpansion (γ : ℝ) :
    RadialExpansion (fun α z ↦ multiplierSymbol α γ z) := by
  exact (RadialExpansion.const 1).add
    (((RadialExpansion.const ((γ : ℂ) - 1)).mul RadialExpansion.discount).mul RadialExpansion.inv)

/-- Each entry of either discounted point row has a radial expansion. -/
noncomputable def pointRow_radialExpansion (b i : Fin 2) :
    RadialExpansion (fun α z ↦ pointRow α z b i) := by
  by_cases hi : i = 0
  · simpa only [pointRow, hi, ite_true] using RadialExpansion.const 1
  · by_cases hb : b = 0
    · simpa only [pointRow, hi, hb, ite_false, ite_true] using delaySymbol_radialExpansion
    · simpa only [pointRow, hi, hb, ite_false] using RadialExpansion.const 0

/-- Each entry of either discounted normal row has a radial expansion for every real `γ`. -/
noncomputable def normalRow_radialExpansion (γ : ℝ) (b i : Fin 2) :
    RadialExpansion (fun α z ↦ normalRow α γ z b i) := by
  by_cases hb : b = 0
  · by_cases hi : i = 0
    · simpa only [normalRow, hi, hb, ite_true] using delaySymbol_radialExpansion.neg
    · simpa only [normalRow, hi, hb, ite_false, ite_true] using
        (multiplierSymbol_radialExpansion γ).neg
  · by_cases hi : i = 0
    · simpa only [normalRow, hi, hb, ite_false, ite_true] using RadialExpansion.const 0
    · simpa only [normalRow, hi, hb, ite_false] using multiplierSymbol_radialExpansion γ

/-- The finite lag multiplier in each block has a radial expansion obtained by
summing the weighted contributions from both lag directions. -/
noncomputable def lagMultiplier_radialExpansion {ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2) :
    RadialExpansion (fun α z ↦ lagMultiplier c α z b) := by
  let A := RadialExpansion.discount
  let Z := RadialExpansion.inv
  let T (i : Fin ℓ) :=
    ((RadialExpansion.const (c.backward b i)).mul
      ((RadialExpansion.const 1).sub ((A.pow (i.val + 1)).mul (Z.pow (i.val + 1))))).add
    ((RadialExpansion.const (c.forward b i)).mul
      ((A.pow (2 * (i.val + 1))).sub
        ((A.pow (i.val + 1)).mul
          ((RadialExpansion.constant (fun z : ℂ ↦ z)
            (fun _ _ ↦ continuousAt_id)).pow (i.val + 1)))))
  exact (RadialExpansion.const c.omega).add (RadialExpansion.sum _ T)

/-- Each entry of the unsymmetrized supply has a radial expansion obtained by
summing the products of conjugated normal entries, lag multipliers, and point entries. -/
noncomputable def rawSupplySymbol_radialExpansion {ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ)
    (i j : Fin 2) : RadialExpansion (fun α z ↦ rawSupplySymbol c α γ z i j) := by
  exact RadialExpansion.sum _ (fun b : Fin 2 ↦
    (((normalRow_radialExpansion γ b i).star).mul
      (lagMultiplier_radialExpansion c b)).mul (pointRow_radialExpansion b j))

/-- Each supply entry has an exact radial expansion about discount `1`.
The remainder is constructed algebraically from the negative Hermitian part
and the residual-square correction, and is jointly continuous wherever `z ≠ 0`. -/
noncomputable def supplySymbol_radialExpansion {ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ)
    (i j : Fin 2) : RadialExpansion (fun α z ↦ supplySymbol c α γ z i j) := by
  let A := rawSupplySymbol_radialExpansion c γ i j
  let B := rawSupplySymbol_radialExpansion c γ j i
  let D := delaySymbol_radialExpansion
  let H := ((RadialExpansion.const (1 / 2)).mul (A.add B.star)).neg
  let E := (((RadialExpansion.const c.epsilon).mul (D.star.mul D)).mul
    (RadialExpansion.const (residualCoordinateMatrix i j)))
  have h :
      (fun α z ↦
        -((1 / 2 : ℂ) * (rawSupplySymbol c α γ z i j + star (rawSupplySymbol c α γ z j i))) -
          (c.epsilon : ℂ) * (star (delaySymbol α z) * delaySymbol α z) *
            residualCoordinateMatrix i j) =
        (fun α z ↦ supplySymbol c α γ z i j) := by
    funext α z
    simp only [supplySymbol, hermitianPart, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  exact Eq.mp (congrArg RadialExpansion h) (H.sub E)

end ADMM.UnitCircle
