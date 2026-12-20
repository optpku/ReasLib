/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Bilateral
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol
public import ReasLib.Optimization.Algorithms.ADMM.DiscountedSequence

/-!
# Fourier symbols of the discounted ADMM operators

On bilateral ℓ² sequences the discounted difference and multiplier-normal
operators are linear combinations of the identity and the one-step delay.
Fourier synthesis turns these operators into multiplication by their symbols
almost everywhere. The point and normal outputs likewise become row products
with the two-component frequency state, and Parseval gives the residual energy
as a Haar integral.

Discounting and zero extension send a delay by `j` in a one-sided history to
the bilateral delay multiplied by `α^j`.
-/

@[expose] public section

namespace ADMM.UnitCircle.Fourier

open MeasureTheory

noncomputable section

/-- The true discounted difference operator on bilateral square-summable sequences. -/
def difference (α : ℝ) (x : TimeSequence) : TimeSequence :=
  x - (α : ℂ) • delay 1 x

/-- At each time, the discounted difference subtracts the preceding value scaled by `α`. -/
theorem difference_apply (α : ℝ) (x : TimeSequence) (k : ℤ) :
    difference α x k = x k - (α : ℂ) * delay 1 x k := rfl

/-- The multiplier-normal operator `I + (γ−1)αS`. -/
def multiplierNormal (α γ : ℝ) (x : TimeSequence) : TimeSequence :=
  x + (((γ - 1) * α : ℝ) : ℂ) • delay 1 x

/-- At each time, the multiplier adds the preceding value scaled by `(γ - 1) * α`. -/
theorem multiplierNormal_apply (α γ : ℝ) (x : TimeSequence) (k : ℤ) :
    multiplierNormal α γ x k = x k + (((γ - 1) * α : ℝ) : ℂ) *
      delay 1 x k := rfl

/-- Synthesis of the discounted bilateral difference is represented almost everywhere by
multiplication by the delay symbol at the oriented circle coordinate. -/
theorem transform_difference_ae (α : ℝ) (x : TimeSequence) :
    transform (difference α x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ delaySymbol α (circlePoint t) * transform x t) := by
  filter_upwards [transform_sub_ae x ((α : ℂ) • delay 1 x),
    transform_smul_ae (α : ℂ) (delay 1 x), transform_delay_ae 1 x] with t hsub hsmul hd
  change transform (x - (α : ℂ) • delay 1 x) t = _
  rw [hsub, hsmul, hd, delaySymbol, circlePoint_inv]
  ring

/-- The squared modulus of the synthesized discounted difference agrees almost everywhere
with the squared modulus of the synthesis multiplied by the delay symbol. -/
theorem residual_integrand_ae (α : ℝ) (x : TimeSequence) :
    (fun t ↦ Complex.normSq (transform (difference α x) t)) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ Complex.normSq (delaySymbol α (circlePoint t) * transform x t)) := by
  filter_upwards [transform_difference_ae α x] with t ht
  rw [ht]

/-- The squared modulus of the delay symbol times the Fourier synthesis of a bilateral
sequence is Haar integrable. -/
theorem residual_integrand_integrable (α : ℝ) (x : TimeSequence) :
    Integrable (fun t ↦ Complex.normSq (delaySymbol α (circlePoint t) * transform x t))
      AddCircle.haarAddCircle :=
  (transformed_normSq_integrable (difference α x)).congr (residual_integrand_ae α x)

/-- The Haar integral of the squared modulus of the delay symbol times the Fourier synthesis
equals the squared norm of the discounted bilateral difference. -/
theorem residual_integrand_integral (α : ℝ) (x : TimeSequence) :
    (∫ t : AddCircle (1 : ℝ),
      Complex.normSq (delaySymbol α (circlePoint t) * transform x t)
        ∂AddCircle.haarAddCircle) = ‖difference α x‖ ^ 2 := by
  rw [← integral_congr_ae (residual_integrand_ae α x), transformed_normSq_integral]

/-- Synthesis of the bilateral multiplier-normal operator is represented almost everywhere by
multiplication by the normal multiplier symbol at the oriented circle coordinate. -/
theorem transform_multiplierNormal_ae (α γ : ℝ) (x : TimeSequence) :
    transform (multiplierNormal α γ x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ multiplierSymbol α γ (circlePoint t) * transform x t) := by
  filter_upwards [transform_add_ae x ((((γ - 1) * α : ℝ) : ℂ) • delay 1 x),
    transform_smul_ae (((γ - 1) * α : ℝ) : ℂ) (delay 1 x),
    transform_delay_ae 1 x] with t hadd hsmul hd
  change transform (x + (((γ - 1) * α : ℝ) : ℂ) • delay 1 x) t = _
  rw [hadd, hsmul, hd, multiplierSymbol, circlePoint_inv]
  push_cast
  ring

/-- The two actual graph outputs in discounted state coordinates `(eta,w)`. -/
def pointSignal (α : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) : TimeSequence :=
  if b = 0 then s 0 + difference α (s 1) else s 0

/-- The first point row adds the first state value and the discounted difference of the second. -/
theorem pointSignal_first_apply (α : ℝ) (s : Fin 2 → TimeSequence) (k : ℤ) :
    pointSignal α s 0 k = s 0 k + difference α (s 1) k := rfl

/-- The second point row evaluates the first state component at the given time. -/
theorem pointSignal_second_apply (α : ℝ) (s : Fin 2 → TimeSequence) (k : ℤ) :
    pointSignal α s 1 k = s 0 k := rfl

/-- The corresponding two actual graph normals. -/
def normalSignal (α γ : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) : TimeSequence :=
  if b = 0 then -difference α (s 0) - multiplierNormal α γ (s 1)
  else multiplierNormal α γ (s 1)

/-- The first normal row subtracts the multiplier on the second state from the negative
discounted difference of the first state at the given time. -/
theorem normalSignal_first_apply (α γ : ℝ) (s : Fin 2 → TimeSequence) (k : ℤ) :
    normalSignal α γ s 0 k = -difference α (s 0) k -
      multiplierNormal α γ (s 1) k := rfl

/-- The second normal row evaluates the multiplier on the second state component. -/
theorem normalSignal_second_apply (α γ : ℝ) (s : Fin 2 → TimeSequence) (k : ℤ) :
    normalSignal α γ s 1 k = multiplierNormal α γ (s 1) k := rfl

/-- The two-component frequency state evaluates the Fourier synthesis of each time sequence
at the given circle point. -/
def frequencyState (s : Fin 2 → TimeSequence) (t : AddCircle (1 : ℝ)) : Fin 2 → ℂ :=
  fun i ↦ transform (s i) t

/-- The synthesis of each graph output agrees almost everywhere with the complex dot product
of its point row and the frequency state. -/
theorem transform_pointSignal_ae (α : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) :
    transform (pointSignal α s b) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ dotProduct (pointRow α (circlePoint t) b) (frequencyState s t)) := by
  fin_cases b
  · filter_upwards [transform_add_ae (s 0) (difference α (s 1)),
      transform_difference_ae α (s 1)] with t hadd hd
    change transform (s 0 + difference α (s 1)) t = _
    rw [hadd, hd]
    simp [pointRow, frequencyState, Fin.sum_univ_two, dotProduct]
  · exact Filter.Eventually.of_forall fun t ↦ by
      simp [pointSignal, pointRow, frequencyState, dotProduct]

/-- The synthesis of each graph normal agrees almost everywhere with the complex dot product
of its normal row and the frequency state. -/
theorem transform_normalSignal_ae (α γ : ℝ) (s : Fin 2 → TimeSequence) (b : Fin 2) :
    transform (normalSignal α γ s b) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ dotProduct (normalRow α γ (circlePoint t) b) (frequencyState s t)) := by
  fin_cases b
  · filter_upwards [transform_sub_ae (-difference α (s 0)) (multiplierNormal α γ (s 1)),
      transform_neg_ae (difference α (s 0)), transform_difference_ae α (s 0),
      transform_multiplierNormal_ae α γ (s 1)] with t hsub hneg hd hm
    change transform (-difference α (s 0) - multiplierNormal α γ (s 1)) t = _
    rw [hsub, hneg, hd, hm]
    simp [normalRow, frequencyState, Fin.sum_univ_two, dotProduct, sub_eq_add_neg]
  · filter_upwards [transform_multiplierNormal_ae α γ (s 1)] with t hm
    simpa [normalSignal, normalRow, frequencyState, Fin.sum_univ_two, dotProduct] using hm

end

end ADMM.UnitCircle.Fourier

namespace ADMM.UnitCircle.Initialized

open Supply

/-- Discounting and zero extension turn a real one-sided delay into exactly
`α^j` times the true bilateral Hilbert-space delay. -/
theorem complexLp_zeroDelay {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (j : ℕ) (a : Fin m) :
    complexLp α (zeroDelay x j) (hx.zeroDelay j) a =
      ((α : ℂ) ^ j) • Fourier.delay (j : ℤ) (complexLp α x hx a) := by
  apply lp.ext
  funext k
  simp only [lp.coeFn_smul, Pi.smul_apply, complexLp_apply]
  change complexSequence α (zeroDelay x j) a k =
    ((α : ℂ) ^ j) * Fourier.delay (j : ℤ) (complexLp α x hx a) k
  rw [Fourier.delay_apply, complexLp_apply]
  cases k with
  | ofNat k =>
    change complexSequence α (zeroDelay x j) a (k : ℤ) =
      ((α : ℂ) ^ j) * complexSequence α x a ((k : ℤ) - j)
    rw [complexSequence_nat, complexSequence_delay_nat]
    by_cases hj : j ≤ k
    · simp only [zeroDelay, ite_eq_left hj]
      have hpow : α ^ k = α ^ j * α ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hpow]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    · simp [zeroDelay, hj]
  | negSucc k =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    have hneg' : ¬ (0 : ℤ) ≤ Int.negSucc k - (j : ℤ) := by omega
    simp only [complexSequence, extendZero, ite_eq_right hneg, ite_eq_right hneg', mul_zero]

/-- The discounted bilateral first difference represents the zero-padded real first
difference of a square-summable signal in each coordinate. -/
theorem complexLp_difference {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (a : Fin m) :
    complexLp α (x - zeroDelay x 1) (hx.sub (hx.zeroDelay 1)) a =
      Fourier.difference α (complexLp α x hx a) := by
  rw [complexLp_sub α x (zeroDelay x 1) hx (hx.zeroDelay 1) a,
    complexLp_zeroDelay α x hx 1 a]
  simp only [pow_one, Fourier.difference, Int.natCast_one]

end ADMM.UnitCircle.Initialized
