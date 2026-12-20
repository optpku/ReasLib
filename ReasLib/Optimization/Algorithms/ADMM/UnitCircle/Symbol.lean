/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The discounted ADMM supply symbol

Each of the two blocks has nonnegative forward and backward lag weights.
The corresponding Fourier multipliers combine with the point and normal
rows to give a two-by-two matrix. The supply symbol is the negative
Hermitian part of that matrix, with a squared-delay penalty on the second
coordinate.

The symbol vanishes at zero frequency and unit discount. Its affine
dependence on the multiplier parameter makes endpoint bounds applicable
throughout the intervening interval.
-/

@[expose] public section

open scoped BigOperators

namespace ADMM.UnitCircle

/-- The two blocks are indexed by `0 = F` and `1 = J`. Index `i : Fin ℓ`
represents lag `i.val + 1`, so no unused zero-lag coefficient is included. -/
structure LagWeights (ℓ : ℕ) where
  backward : Fin 2 → Fin ℓ → ℝ
  forward : Fin 2 → Fin ℓ → ℝ
  omega : ℝ
  epsilon : ℝ
  backward_nonneg : ∀ b i, 0 ≤ backward b i
  forward_nonneg : ∀ b i, 0 ≤ forward b i
  omega_pos : 0 < omega
  epsilon_pos : 0 < epsilon

/-- The signed first moment of the backward weights minus the forward weights in one block. -/
noncomputable def firstMoment {ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2) : ℝ :=
  ∑ i : Fin ℓ, (i.val + 1 : ℝ) * (c.backward b i - c.forward b i)

/-- Equality of the two signed moments removes the first-order zero-frequency
term contributed by the lag multipliers. -/
def BalancedMoments {ℓ : ℕ} (c : LagWeights ℓ) : Prop :=
  firstMoment c 0 = firstMoment c 1

/-- `d_α = 1 - α z⁻¹`. -/
noncomputable def delaySymbol (α : ℝ) (z : ℂ) : ℂ :=
  1 - (α : ℂ) * z⁻¹

/-- On the unit circle, the squared norm of the discounted delay is the undamped
squared norm scaled by the discount plus the squared radial distance `(1 - α)²`. -/
theorem normSq_delaySymbol {α : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (delaySymbol α z) =
      (1 - α) ^ 2 + α * Complex.normSq (delaySymbol 1 z) := by
  have hi : Complex.normSq z⁻¹ = 1 := by
    rw [Complex.normSq_inv, Complex.normSq_eq_norm_sq, hz]
    norm_num
  simp [delaySymbol, Complex.normSq_sub, Complex.normSq_mul, hi, Complex.normSq_ofReal,
    Complex.mul_re]
  ring

/-- On the complex unit circle, the squared norm of the undamped delay symbol
equals the squared distance to the zero-frequency point `1`. -/
theorem normSq_delaySymbol_one_eq_dist_sq {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (delaySymbol 1 z) = dist z 1 ^ 2 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have h : delaySymbol 1 z = (z - 1) / z := by
    simp only [delaySymbol, Complex.ofReal_one, one_mul]
    field_simp [hz0]
  rw [Complex.normSq_eq_norm_sq, h, norm_div, hz, div_one, dist_eq_norm]

/-- `b_(α,γ) = 1 + (γ-1) α z⁻¹`. -/
noncomputable def multiplierSymbol (α γ : ℝ) (z : ℂ) : ℂ :=
  1 + ((γ : ℂ) - 1) * (α : ℂ) * z⁻¹

/-- The two point rows in discounted Fourier coordinates `(η,w)`. -/
noncomputable def pointRow (α : ℝ) (z : ℂ) (b : Fin 2) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then 1 else if b = 0 then delaySymbol α z else 0

/-- The two normal rows in discounted Fourier coordinates `(η,w)`. -/
noncomputable def normalRow (α γ : ℝ) (z : ℂ) (b : Fin 2) : Fin 2 → ℂ :=
  fun i ↦ if b = 0 then
    (if i = 0 then -delaySymbol α z else -multiplierSymbol α γ z)
  else if i = 0 then 0 else multiplierSymbol α γ z

/-- The finite discounted multiplier `Λ_b(α,z)`, retaining both lag directions. -/
noncomputable def lagMultiplier {ℓ : ℕ} (c : LagWeights ℓ)
    (α : ℝ) (z : ℂ) (b : Fin 2) : ℂ :=
  (c.omega : ℂ) + ∑ i : Fin ℓ,
    ((c.backward b i : ℂ) *
      (1 - (α : ℂ) ^ (i.val + 1) * (z⁻¹) ^ (i.val + 1)) +
    (c.forward b i : ℂ) *
      ((α : ℂ) ^ (2 * (i.val + 1)) - (α : ℂ) ^ (i.val + 1) * z ^ (i.val + 1)))

/-- The unsymmetrized matrix `∑_b n_b* Λ_b p_b`. -/
noncomputable def rawSupplySymbol {ℓ : ℕ} (c : LagWeights ℓ)
    (α γ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ ∑ b : Fin 2,
    star (normalRow α γ z b i) * lagMultiplier c α z b * pointRow α z b j

/-- The Hermitian part of a complex matrix. -/
noncomputable def hermitianPart (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (M + M.conjTranspose)

/-- The residual coordinate matrix `E₂₂ = diag(0,1)`. -/
noncomputable def residualCoordinateMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 1 then 1 else 0)

/-- The supply symbol is the negative Hermitian part of the raw symbol minus the residual-square
penalty on the second coordinate. -/
noncomputable def supplySymbol {ℓ : ℕ} (c : LagWeights ℓ)
    (α γ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -hermitianPart (rawSupplySymbol c α γ z) -
    ((c.epsilon * Complex.normSq (delaySymbol α z) : ℝ) : ℂ) • residualCoordinateMatrix

/-- Taking the Hermitian part always produces a Hermitian matrix. -/
theorem hermitianPart_isHermitian (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (hermitianPart M).IsHermitian := by
  simp [Matrix.IsHermitian, hermitianPart, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, add_comm]

/-- The residual coordinate correction is Hermitian. -/
theorem residualCoordinateMatrix_isHermitian : residualCoordinateMatrix.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [residualCoordinateMatrix]

/-- The supply symbol is Hermitian at every complex argument, so it can be used in Hermitian
matrix order comparisons. -/
theorem supplySymbol_isHermitian {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ) (z : ℂ) :
    (supplySymbol c α γ z).IsHermitian := by
  apply (hermitianPart_isHermitian _).neg.sub
  apply residualCoordinateMatrix_isHermitian.smul
  simp [isSelfAdjoint_iff]

/-- The delay symbol vanishes at zero frequency with no discount. -/
@[simp] theorem delaySymbol_one_one : delaySymbol 1 1 = 0 := by
  simp [delaySymbol]

/-- At zero frequency with no discount, the multiplier symbol equals the real factor `γ`. -/
@[simp] theorem multiplierSymbol_one_one (γ : ℝ) : multiplierSymbol 1 γ 1 = γ := by
  simp [multiplierSymbol]

/-- At the undamped zero frequency, every lag term vanishes. -/
@[simp] theorem lagMultiplier_one_one {ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2) :
    lagMultiplier c 1 1 b = c.omega := by
  simp [lagMultiplier]

/-- The two origin-row contributions cancel exactly at zero frequency. -/
@[simp] theorem rawSupplySymbol_one_one {ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ) :
    rawSupplySymbol c 1 γ 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawSupplySymbol, normalRow, pointRow, Fin.sum_univ_two]

/-- The supply symbol vanishes at zero frequency with no discount. -/
@[simp] theorem supplySymbol_one_one {ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ) :
    supplySymbol c 1 γ 1 = 0 := by
  simp [supplySymbol, hermitianPart]

/-- The normal rows depend affinely on the multiplier factor. -/
theorem normalRow_affine (α γ₀ γ₁ θ : ℝ) (z : ℂ) (b i : Fin 2) :
    normalRow α ((1 - θ) * γ₀ + θ * γ₁) z b i =
      ((1 - θ : ℝ) : ℂ) * normalRow α γ₀ z b i +
        (θ : ℂ) * normalRow α γ₁ z b i := by
  fin_cases b <;> fin_cases i <;>
    simp [normalRow, multiplierSymbol, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub] <;> ring

/-- Multiplying by fixed lag and point rows preserves this affine dependence. -/
theorem rawSupplySymbol_affine {ℓ : ℕ} (c : LagWeights ℓ)
    (α γ₀ γ₁ θ : ℝ) (z : ℂ) :
    rawSupplySymbol c α ((1 - θ) * γ₀ + θ * γ₁) z =
      ((1 - θ : ℝ) : ℂ) • rawSupplySymbol c α γ₀ z +
        (θ : ℂ) • rawSupplySymbol c α γ₁ z := by
  ext i j
  simp only [rawSupplySymbol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    normalRow_affine, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Taking the Hermitian part is linear with respect to real coefficients. -/
theorem hermitianPart_real_combination (M N : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) :
    hermitianPart ((a : ℂ) • M + (b : ℂ) • N) =
      (a : ℂ) • hermitianPart M + (b : ℂ) • hermitianPart N := by
  ext i j
  simp [hermitianPart, Matrix.conjTranspose_apply]
  ring

/-- For arbitrary real interpolation parameters, the supply matrix is affine in the multiplier
factor. The residual penalty is preserved, so endpoint verification for fixed weights covers
the intervening interval. -/
theorem supplySymbol_affine {ℓ : ℕ} (c : LagWeights ℓ)
    (α γ₀ γ₁ θ : ℝ) (z : ℂ) :
    supplySymbol c α ((1 - θ) * γ₀ + θ * γ₁) z =
      ((1 - θ : ℝ) : ℂ) • supplySymbol c α γ₀ z +
        (θ : ℂ) • supplySymbol c α γ₁ z := by
  rw [supplySymbol, rawSupplySymbol_affine, hermitianPart_real_combination]
  ext i j
  simp [supplySymbol, Complex.ofReal_sub]
  ring

end ADMM.UnitCircle
