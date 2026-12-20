/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.FourierOperators
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagOperator
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.SupplyAlgebra

/-!
# Parseval identity for the discounted ADMM supply

Each bilateral lag pairing is the Haar integral of the real part of its
Fourier integrand, with both directions of every lag retained in the
multiplier. Summing the block pairings expresses the time-domain supply as
the negative integral of the supply symbol's quadratic form minus the
weighted squared norm of the discounted difference of the second state
component.
-/

@[expose] public section

namespace ADMM.UnitCircle.Fourier

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

set_option maxHeartbeats 2000000

/-- The frequency integrand of a block lag pairing multiplies the conjugated normal-row
evaluation by the full lag multiplier and the point-row evaluation. -/
def blockIntegrand {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ)
    (s : Fin 2 → TimeSequence) (b : Fin 2) (t : AddCircle (1 : ℝ)) : ℂ :=
  conj (normalRow α γ (circlePoint t) b ⬝ᵥ frequencyState s t) *
    lagMultiplier c α (circlePoint t) b *
      (pointRow α (circlePoint t) b ⬝ᵥ frequencyState s t)

/-- The conjugate product of the transformed normal signal and the transformed lag-operated
point signal agrees almost everywhere with the frequency integrand of the block pairing. -/
theorem blockIntegrand_ae {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ)
    (s : Fin 2 → TimeSequence) (b : Fin 2) :
    (fun t ↦ conj (transform (normalSignal α γ s b) t) *
      transform (lagOperator c α b (pointSignal α s b)) t) =ᵐ[AddCircle.haarAddCircle]
        blockIntegrand c α γ s b := by
  filter_upwards [transform_normalSignal_ae α γ s b,
    transform_lagOperator_ae c α b (pointSignal α s b),
    transform_pointSignal_ae α s b] with t hn hl hp
  rw [hn, hl, hp]
  dsimp [blockIntegrand]
  ring

/-- The complex frequency integrand of each block lag pairing is Haar integrable. -/
theorem blockIntegrand_integrable {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ)
    (s : Fin 2 → TimeSequence) (b : Fin 2) :
    Integrable (blockIntegrand c α γ s b) AddCircle.haarAddCircle :=
  (transformed_pair_integrable (normalSignal α γ s b)
    (lagOperator c α b (pointSignal α s b))).congr (blockIntegrand_ae c α γ s b)

/-- The real part of each bilateral block lag pairing equals the Haar integral of the real
part of its frequency integrand. -/
theorem block_pairing_parseval {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ)
    (s : Fin 2 → TimeSequence) (b : Fin 2) :
    (inner ℂ (normalSignal α γ s b) (lagOperator c α b (pointSignal α s b))).re =
      ∫ t : AddCircle (1 : ℝ), (blockIntegrand c α γ s b t).re
        ∂AddCircle.haarAddCircle := by
  rw [transformed_pair_integral]
  rw [integral_congr_ae (blockIntegrand_ae c α γ s b)]
  exact (integral_re (blockIntegrand_integrable c α γ s b)).symm

/-- The real total supply, without its residual correction, in bilateral L² coordinates. -/
def timeSupply {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ) (s : Fin 2 → TimeSequence) : ℝ :=
  ∑ b : Fin 2,
    (inner ℂ (normalSignal α γ s b) (lagOperator c α b (pointSignal α s b))).re

/-- The discounted supply quadratic evaluated on the Fourier synthesis of the two-component
state is Haar integrable, including its residual-square term. -/
theorem supply_quadratic_integrable {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ)
    (s : Fin 2 → TimeSequence) :
    Integrable (fun t ↦ quadratic (supplySymbol c α γ (circlePoint t))
      (frequencyState s t)) AddCircle.haarAddCircle := by
  have hsum := integrable_finsetSum Finset.univ
    (fun b _ ↦ (blockIntegrand_integrable c α γ s b).re)
  have hr := (residual_integrand_integrable α (s 1)).const_mul c.epsilon
  apply (hsum.neg.sub hr).congr
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [Pi.sub_apply, Pi.neg_apply, RCLike.re_to_complex, supplySymbol_quadratic, blockIntegrand, frequencyState]

/-- The discounted bilateral supply equals the negative Haar integral of its frequency
quadratic minus the epsilon-weighted squared norm of the second component's discounted
difference. The lag pairing retains both directions of every lag. -/
theorem supply_pairing_parseval {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ)
    (s : Fin 2 → TimeSequence) :
    timeSupply c α γ s =
      -(∫ t : AddCircle (1 : ℝ),
        quadratic (supplySymbol c α γ (circlePoint t)) (frequencyState s t)
          ∂AddCircle.haarAddCircle) - c.epsilon * ‖difference α (s 1)‖ ^ 2 := by
  have hi : (∫ t : AddCircle (1 : ℝ),
      quadratic (supplySymbol c α γ (circlePoint t)) (frequencyState s t)
        ∂AddCircle.haarAddCircle) =
      -timeSupply c α γ s - c.epsilon * ‖difference α (s 1)‖ ^ 2 := by
    simp only [supplySymbol_quadratic]
    rw [integral_sub, integral_neg, integral_finsetSum]
    · simp only [integral_const_mul, frequencyState, residual_integrand_integral]
      change -(∑ b : Fin 2, ∫ t : AddCircle (1 : ℝ), (blockIntegrand c α γ s b t).re
        ∂AddCircle.haarAddCircle) - c.epsilon * ‖difference α (s 1)‖ ^ 2 = _
      simp_rw [← block_pairing_parseval]
      rfl
    · exact fun b _ ↦ (blockIntegrand_integrable c α γ s b).re
    · exact (integrable_finsetSum Finset.univ
        (fun b _ ↦ (blockIntegrand_integrable c α γ s b).re)).neg
    · exact (residual_integrand_integrable α (s 1)).const_mul c.epsilon
  linarith

end

end ADMM.UnitCircle.Fourier
