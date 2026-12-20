/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.Fourier.Bilateral
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol

/-!
# Discounted two-sided lag operators

On bilateral square-summable sequences, the block lag operator adds a positive
multiple of the input to a weighted sum of discounted delayed and advanced
differences. Fourier synthesis turns the operator into multiplication by its
lag symbol almost everywhere on the unit circle.

The shift isometries give explicit bounds for the norms of the lag differences.
Taking the maximum of the two block bounds gives one constant controlling the
sum of real pairings with a disturbance by the product of the two coordinate
energy norms.
-/

@[expose] public section

namespace ADMM.UnitCircle.Fourier

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The discounted backward difference at lag `j` subtracts the delay by `j`
scaled by the `j`th power of the discount from the original sequence. -/
def backwardDifference (α : ℝ) (j : ℕ) (x : TimeSequence) : TimeSequence :=
  x - ((α : ℂ) ^ j) • delay (j : ℤ) x

/-- The discounted forward difference at lag `j` subtracts the advance by `j`
scaled by the `j`th power of the discount from the sequence scaled by the
`(2 * j)`th power of the discount. -/
def forwardDifference (α : ℝ) (j : ℕ) (x : TimeSequence) : TimeSequence :=
  ((α : ℂ) ^ (2 * j)) • x - ((α : ℂ) ^ j) • delay (-(j : ℤ)) x

/-- Fourier synthesis of the discounted backward difference at lag `j` agrees
almost everywhere with multiplication by `1 - α^j (z⁻¹)^j` at the oriented circle coordinate `z`. -/
theorem transform_backwardDifference_ae (α : ℝ) (j : ℕ) (x : TimeSequence) :
    transform (backwardDifference α j x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ (1 - (α : ℂ) ^ j * ((circlePoint t)⁻¹) ^ j) * transform x t) := by
  filter_upwards [transform_sub_ae x (((α : ℂ) ^ j) • delay (j : ℤ) x),
    transform_smul_ae ((α : ℂ) ^ j) (delay (j : ℤ) x),
    transform_delay_ae (j : ℤ) x] with t hsub hs hd
  change transform (x - ((α : ℂ) ^ j) • delay (j : ℤ) x) t = _
  rw [hsub, hs, hd, backward_character]
  ring

/-- Fourier synthesis of the discounted forward difference at lag `j` agrees
almost everywhere with multiplication by `α^(2 * j) - α^j z^j` at the oriented circle coordinate `z`. -/
theorem transform_forwardDifference_ae (α : ℝ) (j : ℕ) (x : TimeSequence) :
    transform (forwardDifference α j x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ ((α : ℂ) ^ (2 * j) - (α : ℂ) ^ j * circlePoint t ^ j) * transform x t) := by
  filter_upwards [transform_sub_ae (((α : ℂ) ^ (2 * j)) • x)
      (((α : ℂ) ^ j) • delay (-(j : ℤ)) x),
    transform_smul_ae ((α : ℂ) ^ (2 * j)) x,
    transform_smul_ae ((α : ℂ) ^ j) (delay (-(j : ℤ)) x),
    transform_delay_ae (-(j : ℤ)) x] with t hsub hs₁ hs₂ hd
  change transform (((α : ℂ) ^ (2 * j)) • x -
    ((α : ℂ) ^ j) • delay (-(j : ℤ)) x) t = _
  rw [hsub, hs₁, hs₂, hd, forward_character]
  ring

/-- For block `b`, the contribution of index `i` is the weighted sum of the
backward and forward differences at lag `i.val + 1`. -/
def lagTerm {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) (b : Fin 2)
    (i : Fin ℓ) (x : TimeSequence) : TimeSequence :=
  (c.backward b i : ℂ) • backwardDifference α (i.val + 1) x +
    (c.forward b i : ℂ) • forwardDifference α (i.val + 1) x

/-- The finite lag operator for block `b` adds the weighted lag contributions
to the input sequence scaled by `c.omega`. -/
def lagOperator {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (x : TimeSequence) : TimeSequence :=
  (c.omega : ℂ) • x + ∑ i, lagTerm c α b i x

/-- Fourier synthesis of one weighted lag contribution agrees almost everywhere
with multiplication by the weighted sum of the backward and forward symbols at that lag. -/
theorem transform_lagTerm_ae {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (i : Fin ℓ) (x : TimeSequence) :
    transform (lagTerm c α b i x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ ((c.backward b i : ℂ) *
        (1 - (α : ℂ) ^ (i.val + 1) * ((circlePoint t)⁻¹) ^ (i.val + 1)) +
        (c.forward b i : ℂ) * ((α : ℂ) ^ (2 * (i.val + 1)) -
          (α : ℂ) ^ (i.val + 1) * circlePoint t ^ (i.val + 1))) * transform x t) := by
  filter_upwards [transform_add_ae
      ((c.backward b i : ℂ) • backwardDifference α (i.val + 1) x)
      ((c.forward b i : ℂ) • forwardDifference α (i.val + 1) x),
    transform_smul_ae (c.backward b i : ℂ) (backwardDifference α (i.val + 1) x),
    transform_smul_ae (c.forward b i : ℂ) (forwardDifference α (i.val + 1) x),
    transform_backwardDifference_ae α (i.val + 1) x,
    transform_forwardDifference_ae α (i.val + 1) x] with t ha hs₁ hs₂ hb hf
  change transform ((c.backward b i : ℂ) • backwardDifference α (i.val + 1) x +
    (c.forward b i : ℂ) • forwardDifference α (i.val + 1) x) t = _
  rw [ha, hs₁, hs₂, hb, hf]
  ring

/-- Fourier synthesis of the finite lag operator agrees almost everywhere with
multiplication by its discounted symbol at the oriented circle coordinate. -/
theorem transform_lagOperator_ae {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (x : TimeSequence) :
    transform (lagOperator c α b x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ lagMultiplier c α (circlePoint t) b * transform x t) := by
  have hi := Filter.eventually_all.mpr (fun i ↦ transform_lagTerm_ae c α b i x)
  filter_upwards [transform_add_ae ((c.omega : ℂ) • x) (∑ i, lagTerm c α b i x),
    transform_smul_ae (c.omega : ℂ) x,
    transform_finsetSum_ae Finset.univ (fun i ↦ lagTerm c α b i x), hi] with t ha hs hsum hterm
  change transform ((c.omega : ℂ) • x + ∑ i, lagTerm c α b i x) t = _
  rw [ha, hs, hsum]
  simp only [hterm, lagMultiplier, add_mul, Finset.sum_mul]

/-- The discounted backward difference at lag `j` has norm at most
`(1 + |α| ^ j) * ‖x‖`. -/
theorem backwardDifference_norm_le (α : ℝ) (j : ℕ) (x : TimeSequence) :
    ‖backwardDifference α j x‖ ≤ (1 + |α| ^ j) * ‖x‖ := by
  calc
    ‖backwardDifference α j x‖ ≤ ‖x‖ + ‖((α : ℂ) ^ j) • delay (j : ℤ) x‖ :=
      norm_sub_le _ _
    _ = (1 + |α| ^ j) * ‖x‖ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, delay_norm]
      ring

/-- The discounted forward difference at lag `j` has norm at most
`(|α| ^ (2 * j) + |α| ^ j) * ‖x‖`. -/
theorem forwardDifference_norm_le (α : ℝ) (j : ℕ) (x : TimeSequence) :
    ‖forwardDifference α j x‖ ≤ (|α| ^ (2 * j) + |α| ^ j) * ‖x‖ := by
  calc
    ‖forwardDifference α j x‖ ≤
        ‖((α : ℂ) ^ (2 * j)) • x‖ + ‖((α : ℂ) ^ j) • delay (-(j : ℤ)) x‖ :=
      norm_sub_le _ _
    _ = (|α| ^ (2 * j) + |α| ^ j) * ‖x‖ := by
      rw [norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, delay_norm]
      ring

/-- The bound coefficient for a single lag is the sum of the backward and forward
difference bounds weighted by their respective lag weights. -/
def lagTermBound {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) (b : Fin 2) (i : Fin ℓ) : ℝ :=
  c.backward b i * (1 + |α| ^ (i.val + 1)) +
    c.forward b i * (|α| ^ (2 * (i.val + 1)) + |α| ^ (i.val + 1))

/-- The bound coefficient for a block is the positive baseline weight plus the sum
of its weighted lag bound coefficients. -/
def lagBound {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) (b : Fin 2) : ℝ :=
  c.omega + ∑ i, lagTermBound c α b i

/-- Each weighted lag bound coefficient is nonnegative. -/
theorem lagTermBound_nonneg {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (i : Fin ℓ) : 0 ≤ lagTermBound c α b i := by
  dsimp [lagTermBound]
  exact add_nonneg (mul_nonneg (c.backward_nonneg b i) (by positivity))
    (mul_nonneg (c.forward_nonneg b i) (by positivity))

/-- Each block bound is strictly positive because its baseline weight is positive. -/
theorem lagBound_pos {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) (b : Fin 2) :
    0 < lagBound c α b :=
  add_pos_of_pos_of_nonneg c.omega_pos
    (Finset.sum_nonneg (fun i _ ↦ lagTermBound_nonneg c α b i))

/-- The norm of a weighted lag term applied to `x` is at most its bound coefficient
times `‖x‖`. -/
theorem lagTerm_norm_le {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (i : Fin ℓ) (x : TimeSequence) :
    ‖lagTerm c α b i x‖ ≤ lagTermBound c α b i * ‖x‖ := by
  calc
    ‖lagTerm c α b i x‖ ≤
      ‖(c.backward b i : ℂ) • backwardDifference α (i.val + 1) x‖ +
        ‖(c.forward b i : ℂ) • forwardDifference α (i.val + 1) x‖ := norm_add_le _ _
    _ = c.backward b i * ‖backwardDifference α (i.val + 1) x‖ +
        c.forward b i * ‖forwardDifference α (i.val + 1) x‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (c.backward_nonneg b i),
        abs_of_nonneg (c.forward_nonneg b i)]
    _ ≤ c.backward b i * ((1 + |α| ^ (i.val + 1)) * ‖x‖) +
        c.forward b i * ((|α| ^ (2 * (i.val + 1)) + |α| ^ (i.val + 1)) * ‖x‖) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (backwardDifference_norm_le α _ x) (c.backward_nonneg b i))
        (mul_le_mul_of_nonneg_left (forwardDifference_norm_le α _ x) (c.forward_nonneg b i))
    _ = lagTermBound c α b i * ‖x‖ := by dsimp [lagTermBound]; ring

/-- A finite explicit operator bound for the exact two-sided discounted multiplier. -/
theorem lagOperator_norm_le {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (x : TimeSequence) :
    ‖lagOperator c α b x‖ ≤ lagBound c α b * ‖x‖ := by
  have hs : ‖∑ i, lagTerm c α b i x‖ ≤ (∑ i, lagTermBound c α b i) * ‖x‖ := by
    calc
      _ ≤ ∑ i, ‖lagTerm c α b i x‖ := norm_sum_le _ _
      _ ≤ ∑ i, lagTermBound c α b i * ‖x‖ :=
        Finset.sum_le_sum (fun i _ ↦ lagTerm_norm_le c α b i x)
      _ = _ := (Finset.sum_mul _ _ _).symm
  calc
    ‖lagOperator c α b x‖ ≤ ‖(c.omega : ℂ) • x‖ + ‖∑ i, lagTerm c α b i x‖ :=
      norm_add_le _ _
    _ ≤ c.omega * ‖x‖ + (∑ i, lagTermBound c α b i) * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.omega_pos]
      exact add_le_add le_rfl hs
    _ = lagBound c α b * ‖x‖ := by dsimp [lagBound]; ring

/-- One positive constant controls the actual lag operator in both blocks. -/
def lagUniformBound {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) : ℝ :=
  max (lagBound c α 0) (lagBound c α 1)

/-- The maximum of the two block bounds is strictly positive. -/
theorem lagUniformBound_pos {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) :
    0 < lagUniformBound c α := (lagBound_pos c α 0).trans_le (le_max_left _ _)

/-- Each block bound is at most the maximum of the two block bounds. -/
theorem lagBound_le_uniform {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ) (b : Fin 2) :
    lagBound c α b ≤ lagUniformBound c α := by
  fin_cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- For either block, the lag operator applied to `x` has norm at most the
uniform bound times `‖x‖`. -/
theorem lagOperator_norm_le_uniform {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (x : TimeSequence) :
    ‖lagOperator c α b x‖ ≤ lagUniformBound c α * ‖x‖ :=
  (lagOperator_norm_le c α b x).trans
    (mul_le_mul_of_nonneg_right (lagBound_le_uniform c α b) (norm_nonneg x))

/-- For block `b`, the real part of the inner product of `e` with the lag operator
applied to `y` is at most the uniform lag bound times the two sequence norms. -/
theorem disturbance_coordinate_bound {ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (b : Fin 2) (e y : TimeSequence) :
    (inner ℂ e (lagOperator c α b y)).re ≤ lagUniformBound c α * ‖e‖ * ‖y‖ := by
  calc
    (inner ℂ e (lagOperator c α b y)).re ≤ ‖inner ℂ e (lagOperator c α b y)‖ :=
      Complex.re_le_norm _
    _ ≤ ‖e‖ * ‖lagOperator c α b y‖ := norm_inner_le_norm _ _
    _ ≤ ‖e‖ * (lagUniformBound c α * ‖y‖) :=
      mul_le_mul_of_nonneg_left (lagOperator_norm_le_uniform c α b y) (norm_nonneg e)
    _ = _ := by ring

/-- The sum of real lag pairings over both blocks is bounded by the uniform lag bound
times the product of the square roots of the two coordinate energies. The estimate
also holds in dimension zero. -/
theorem disturbance_cross_bound {ℓ m : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (e y : Fin 2 × Fin m → TimeSequence) :
    (∑ i : Fin 2 × Fin m, (inner ℂ (e i) (lagOperator c α i.1 (y i))).re) ≤
      lagUniformBound c α * Real.sqrt (∑ i : Fin 2 × Fin m, ‖e i‖ ^ 2) *
        Real.sqrt (∑ i : Fin 2 × Fin m, ‖y i‖ ^ 2) := by
  calc
    _ ≤ ∑ i : Fin 2 × Fin m, lagUniformBound c α * ‖e i‖ * ‖y i‖ :=
      Finset.sum_le_sum (fun i _ ↦ disturbance_coordinate_bound c α i.1 (e i) (y i))
    _ = lagUniformBound c α * (∑ i : Fin 2 × Fin m, ‖e i‖ * ‖y i‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ lagUniformBound c α *
        (Real.sqrt (∑ i : Fin 2 × Fin m, ‖e i‖ ^ 2) *
          Real.sqrt (∑ i : Fin 2 × Fin m, ‖y i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖e i‖) (fun i ↦ ‖y i‖))
        (lagUniformBound_pos c α).le
    _ = _ := by ring

/-- With separate block and coordinate indices, the sum of real lag pairings is bounded
by the uniform lag bound times the square roots of the two nested sums of squared norms. -/
theorem disturbance_cross_bound_curried {ℓ m : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (e y : Fin 2 → Fin m → TimeSequence) :
    (∑ b : Fin 2, ∑ a : Fin m, (inner ℂ (e b a) (lagOperator c α b (y b a))).re) ≤
      lagUniformBound c α * Real.sqrt (∑ b : Fin 2, ∑ a : Fin m, ‖e b a‖ ^ 2) *
        Real.sqrt (∑ b : Fin 2, ∑ a : Fin m, ‖y b a‖ ^ 2) := by
  simpa only [Fintype.sum_prod_type] using
    disturbance_cross_bound c α (fun i ↦ e i.1 i.2) (fun i ↦ y i.1 i.2)

end

end ADMM.UnitCircle.Fourier
