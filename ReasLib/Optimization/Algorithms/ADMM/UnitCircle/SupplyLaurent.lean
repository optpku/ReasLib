/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagLaurent
import Mathlib.Tactic.FieldSimp

/-!
# Rational Laurent representation of the ADMM supply

At discount one, the delay, multiplier and point and normal rows have
explicit rational Laurent expressions. Their products and reflected
exponents give the Hermitian supply entries, with conjugation realized by
exponent reversal on the unit circle.

Short formulas for the two diagonal entries and the cross entry give their
coefficients from neighboring lag indices and retain the same unit-circle
evaluations.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate

open ADMM.RefinedEndpoint.Data

/-- The two-term rational Laurent expression for the undamped delay. -/
def delayLaurent : Laurent := [(0, 1), (-1, -1)]

/-- The two-term rational Laurent expression for the undamped multiplier with parameter `γ`. -/
def multiplierLaurent (γ : ℚ) : Laurent := [(0, 1), (-1, γ - 1)]

/-- The rational Laurent expression for coordinate `i` of the undamped point row in block `b`. -/
def pointLaurent (b i : Fin 2) : Laurent :=
  if i = 0 then [(0, 1)] else if b = 0 then delayLaurent else []

/-- The rational Laurent expression for coordinate `i` of the undamped normal row in block `b`,
with multiplier parameter `γ`. -/
def normalLaurent (γ : ℚ) (b i : Fin 2) : Laurent :=
  if b = 0 then
    (if i = 0 then laurentScale (-1) delayLaurent
      else laurentScale (-1) (multiplierLaurent γ))
  else if i = 0 then [] else multiplierLaurent γ

/-- At every complex point, the rational delay expression evaluates to the undamped delay symbol. -/
theorem evaluate_delayLaurent (z : ℂ) :
    evaluateLaurent delayLaurent z = delaySymbol 1 z := by
  simp [delayLaurent, delaySymbol, zpow_neg_one, sub_eq_add_neg]

/-- At every complex point, the rational multiplier expression with parameter `γ` evaluates to
the undamped multiplier symbol. -/
theorem evaluate_multiplierLaurent (γ : ℚ) (z : ℂ) :
    evaluateLaurent (multiplierLaurent γ) z = multiplierSymbol 1 γ z := by
  simp [multiplierLaurent, multiplierSymbol, zpow_neg_one]

/-- At every complex point, the Laurent expression for block `b` and coordinate `i` evaluates to
the corresponding undamped point-row entry. -/
theorem evaluate_pointLaurent (z : ℂ) (b i : Fin 2) :
    evaluateLaurent (pointLaurent b i) z = pointRow 1 z b i := by
  fin_cases b <;> fin_cases i <;>
    simp [pointLaurent, pointRow, evaluate_delayLaurent]

/-- At every complex point, the Laurent expression for block `b` and coordinate `i` evaluates to
the corresponding undamped normal-row entry with multiplier parameter `γ`. -/
theorem evaluate_normalLaurent (γ : ℚ) (z : ℂ) (b i : Fin 2) :
    evaluateLaurent (normalLaurent γ b i) z = normalRow 1 γ z b i := by
  fin_cases b <;> fin_cases i <;>
    simp [normalLaurent, normalRow, evaluateLaurent_scale,
      evaluate_delayLaurent, evaluate_multiplierLaurent]

/-- The unsymmetrized supply is assembled from the actual normal, multiplier,
and point rows, using the same two blocks as the analytic definition. -/
def rawLaurent (γ : ℚ) (i j : Fin 2) : Laurent :=
  laurentMultiply (laurentMultiply (laurentStar (normalLaurent γ 0 i))
    (lagLaurent 0)) (pointLaurent 0 j) ++
  laurentMultiply (laurentMultiply (laurentStar (normalLaurent γ 1 i))
    (lagLaurent 1)) (pointLaurent 1 j)

/-- On the complex unit circle, the Laurent expression for entry `(i, j)` evaluates to the
unsymmetrized supply at discount one with the concrete lag weights. -/
theorem evaluate_rawLaurent (γ : ℚ) {z : ℂ} (hz : ‖z‖ = 1) (i j : Fin 2) :
    evaluateLaurent (rawLaurent γ i j) z = rawSupplySymbol paperWeights 1 γ z i j := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  simp [rawLaurent, evaluateLaurent_append, evaluateLaurent_multiply _ _ hz0,
    evaluateLaurent_star _ hz, evaluate_normalLaurent, evaluate_lagLaurent,
    evaluate_pointLaurent, rawSupplySymbol, Fin.sum_univ_two]

/-- Rational Laurent expression for entry `(i, j)` of the undamped Hermitian supply matrix,
including the squared-delay penalty in the second diagonal entry. -/
def supplyLaurent (γ : ℚ) (i j : Fin 2) : Laurent :=
  laurentScale (-1 / 2) (rawLaurent γ i j ++ laurentStar (rawLaurent γ j i)) ++
    if i = 1 ∧ j = 1 then
      laurentScale (-epsilon) (laurentMultiply delayLaurent (laurentStar delayLaurent))
    else []

/-- On the complex unit circle, every rational Laurent supply entry evaluates to the
corresponding analytic Hermitian supply entry at discount one with the concrete lag weights. -/
theorem evaluate_supplyLaurent (γ : ℚ) {z : ℂ} (hz : ‖z‖ = 1) (i j : Fin 2) :
    evaluateLaurent (supplyLaurent γ i j) z = supplySymbol paperWeights 1 γ z i j := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hnorm : delaySymbol 1 z * star (delaySymbol 1 z) =
      (Complex.normSq (delaySymbol 1 z) : ℂ) := by
    simpa only [Complex.star_def] using Complex.mul_conj (delaySymbol 1 z)
  fin_cases i <;> fin_cases j <;>
    simp [supplyLaurent, evaluateLaurent_append, evaluateLaurent_scale,
      evaluate_rawLaurent _ hz, evaluateLaurent_star _ hz,
      evaluateLaurent_multiply _ _ hz0, evaluate_delayLaurent, hnorm,
      supplySymbol, hermitianPart, Matrix.conjTranspose_apply,
      residualCoordinateMatrix, paperWeights] <;> try ring
  simp only [Complex.star_def] at hnorm
  rw [← hnorm]
  ring

namespace Division

/-- The collected three-term Laurent expression for the squared modulus of the undamped delay. -/
def delayNorm : Laurent := [(-1, -1), (0, 2), (1, -1)]

/-- The symmetrized product of the first lag expression `p` with the exponent reversal
of the undamped delay. -/
def fastDiagonal (p : Laurent) : Laurent :=
  laurentRealPart (laurentMultiply [(0, 1), (1, -1)] p)

/-- The symmetrized product of the first lag expression `p` with the multiplier-delay
factor at `γ`, with the squared-delay penalty subtracted. -/
def fastSecond (γ : ℚ) (p : Laurent) : Laurent :=
  laurentRealPart (laurentMultiply [(0, 2 - γ), (1, γ - 1), (-1, -1)] p) ++
    laurentScale (-epsilon) delayNorm

/-- The reduced cross-entry Laurent expression from the two lag lists `p` and `q`, using
the squared delay and the multiplier with parameter `γ`. -/
def fastCross (γ : ℚ) (p q : Laurent) : Laurent :=
  laurentScale (1 / 2) (laurentMultiply delayNorm p ++
    laurentMultiply [(0, 1), (-1, γ - 1)] (laurentStar p ++ laurentScale (-1) (laurentStar q)))

/-- The short diagonal Laurent factor gives the coefficient at `j` as a half-weighted
difference using adjacent coefficients of `p` at `j` and `-j` and their predecessors. -/
theorem coefficient_fastDiagonal (p : Laurent) (j : ℤ) :
    laurentCoefficient (fastDiagonal p) j =
      (laurentCoefficient p j - laurentCoefficient p (j - 1) +
        laurentCoefficient p (-j) - laurentCoefficient p (-j - 1)) / 2 := by
  simp only [fastDiagonal, laurentRealPart, laurentCoefficient_scale, laurentCoefficient_append,
    laurentCoefficient_star, laurentCoefficient_multiply_cons, laurentCoefficient_multiply_nil]
  simp only [Int.sub_zero, one_mul, neg_one_mul, add_zero]
  ring

/-- The second diagonal coefficient is a weighted sum at `j`, `-j`, and their neighboring
exponents, minus the squared-delay penalty coefficient. -/
theorem coefficient_fastSecond (γ : ℚ) (p : Laurent) (j : ℤ) :
    laurentCoefficient (fastSecond γ p) j =
      ((2 - γ) * (laurentCoefficient p j + laurentCoefficient p (-j)) +
        (γ - 1) * (laurentCoefficient p (j - 1) + laurentCoefficient p (-j - 1)) -
        (laurentCoefficient p (j + 1) + laurentCoefficient p (-j + 1))) / 2 -
      epsilon * laurentCoefficient delayNorm j := by
  simp only [fastSecond, laurentRealPart, laurentCoefficient_scale, laurentCoefficient_append,
    laurentCoefficient_star, laurentCoefficient_multiply_cons, laurentCoefficient_multiply_nil]
  simp only [Int.sub_zero, sub_neg_eq_add, one_mul, neg_one_mul, add_zero]
  ring

/-- The cross coefficient at `j` uses adjacent coefficients of `p` and the reflected
coefficient differences between `p` and `q`. -/
theorem coefficient_fastCross (γ : ℚ) (p q : Laurent) (j : ℤ) :
    laurentCoefficient (fastCross γ p q) j =
      (2 * laurentCoefficient p j - laurentCoefficient p (j - 1) -
        laurentCoefficient p (j + 1) + laurentCoefficient p (-j) - laurentCoefficient q (-j) +
        (γ - 1) * (laurentCoefficient p (-j - 1) - laurentCoefficient q (-j - 1))) / 2 := by
  simp only [fastCross, delayNorm, laurentCoefficient_scale, laurentCoefficient_append,
    laurentCoefficient_star, laurentCoefficient_multiply_cons, laurentCoefficient_multiply_nil]
  simp only [Int.sub_zero, sub_neg_eq_add, neg_sub, neg_neg, one_mul, neg_one_mul, add_zero]
  have hj : -(j + 1) = -j - 1 := by omega
  simp only [hj]
  ring

/-- On the unit circle, the collected squared-delay expression evaluates to the
undamped delay times its complex conjugate. -/
lemma evaluate_delayNorm {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent delayNorm z = delaySymbol 1 z * star (delaySymbol 1 z) := by
  have hzinv : z⁻¹ = star z := by
    simpa only [Complex.star_def] using Complex.inv_eq_conj hz
  simp only [delayNorm, evaluateLaurent_cons, evaluateLaurent_nil, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat, zpow_neg_one, zpow_zero, zpow_one, mul_one, add_zero,
    delaySymbol, Complex.ofReal_one, one_mul, star_sub, star_one]
  have hstar : star z⁻¹ = z := by rw [hzinv, star_star]
  rw [hstar]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  field_simp [hz0]
  ring

/-- On the unit circle, the delay Laurent expression evaluates to the squared modulus
of the undamped delay, the common real factor in the exact quotient identities. -/
theorem evaluate_delayNorm_normSq {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent delayNorm z = (Complex.normSq (delaySymbol 1 z) : ℂ) := by
  rw [evaluate_delayNorm hz]
  simpa only [Complex.star_def] using Complex.mul_conj (delaySymbol 1 z)

/-- On the unit circle, if `p` evaluates to the first lag multiplier, the short diagonal
expression evaluates to entry `(0, 0)` of the supply at discount one with the concrete lag weights. -/
theorem evaluate_fastDiagonal (p : Laurent) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : evaluateLaurent p z = lagMultiplier paperWeights 1 z 0) (γ : ℚ) :
    evaluateLaurent (fastDiagonal p) z = supplySymbol paperWeights 1 γ z 0 0 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hzinv : z⁻¹ = star z := by
    simpa only [Complex.star_def] using Complex.inv_eq_conj hz
  simp only [fastDiagonal, evaluate_laurentRealPart _ hz,
    evaluateLaurent_multiply _ _ hz0, hp]
  simp [supplySymbol, hermitianPart, rawSupplySymbol, normalRow, pointRow,
    Fin.sum_univ_two, residualCoordinateMatrix, delaySymbol, hzinv]
  ring

/-- On the unit circle, the three-term Laurent factor evaluates to the conjugate of
the undamped multiplier at `γ` times the undamped delay. -/
lemma evaluate_multiplierDelayFactor (γ : ℚ) {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent [(0, 2 - γ), (1, γ - 1), (-1, -1)] z =
      star (multiplierSymbol 1 γ z) * delaySymbol 1 z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hzinv : z⁻¹ = star z := by
    simpa only [Complex.star_def] using Complex.inv_eq_conj hz
  have hstar : star z⁻¹ = z := by rw [hzinv, star_star]
  simp only [evaluateLaurent_cons, evaluateLaurent_nil, Rat.cast_sub, Rat.cast_ofNat,
    Rat.cast_one, Rat.cast_neg, zpow_zero, zpow_one, zpow_neg_one, mul_one, add_zero,
    multiplierSymbol, delaySymbol, Complex.ofReal_one, one_mul, star_add, star_mul,
    star_sub, star_one, hstar]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_ratCast, map_ratCast]
  field_simp [hz0]
  ring

/-- On the unit circle, if `p` evaluates to the first lag multiplier, the reduced second
diagonal expression evaluates to entry `(1, 1)` of the supply at discount one with the concrete lag weights. -/
theorem evaluate_fastSecond (γ : ℚ) (p : Laurent) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : evaluateLaurent p z = lagMultiplier paperWeights 1 z 0) :
    evaluateLaurent (fastSecond γ p) z = supplySymbol paperWeights 1 γ z 1 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hnorm : delaySymbol 1 z * star (delaySymbol 1 z) =
      (Complex.normSq (delaySymbol 1 z) : ℂ) := by
    simpa only [Complex.star_def] using Complex.mul_conj (delaySymbol 1 z)
  simp only [fastSecond, evaluateLaurent_append, evaluate_laurentRealPart _ hz,
    evaluateLaurent_multiply _ _ hz0, evaluate_multiplierDelayFactor _ hz, hp,
    evaluateLaurent_scale, evaluate_delayNorm hz, Rat.cast_neg, hnorm]
  simp [supplySymbol, hermitianPart, rawSupplySymbol, normalRow, pointRow,
    Fin.sum_univ_two, residualCoordinateMatrix, paperWeights]
  ring

/-- On the unit circle, if `p` and `q` evaluate to the first and second lag multipliers
respectively, the reduced cross expression evaluates to entry `(0, 1)` of the supply
at discount one with the concrete lag weights. -/
theorem evaluate_fastCross (γ : ℚ) (p q : Laurent) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : evaluateLaurent p z = lagMultiplier paperWeights 1 z 0)
    (hq : evaluateLaurent q z = lagMultiplier paperWeights 1 z 1) :
    evaluateLaurent (fastCross γ p q) z = supplySymbol paperWeights 1 γ z 0 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hfactor : evaluateLaurent [(0, 1), (-1, γ - 1)] z = multiplierSymbol 1 γ z :=
    evaluate_multiplierLaurent γ z
  simp only [fastCross, evaluateLaurent_scale, evaluateLaurent_append,
    evaluateLaurent_multiply _ _ hz0, evaluateLaurent_star _ hz, evaluate_delayNorm hz,
    hfactor, hp, hq, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg,
    neg_one_mul]
  simp [supplySymbol, hermitianPart, rawSupplySymbol, normalRow, pointRow,
    Fin.sum_univ_two, residualCoordinateMatrix]
  ring

end Division

end ADMM.UnitCircle.LowerCertificate
