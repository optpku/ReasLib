/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.CausalSupply
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.ZeroStateSignals
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.SupplySeparation

/-!
# Frequency-domain separation for causal ADMM feedback

For a square-summable two-block output and a discount in `[0, 1)`, the causal
feedback pairing is the sum of the bilateral zero-state time supplies over
the physical coordinates. A positive semidefinite unit-circle supply symbol
after subtraction of the frequency-dependent margin bounds this pairing above
by minus `c₀ * (1 - α) / 6` times the output's coordinate energy.
-/

@[expose] public section

open scoped BigOperators ENNReal ComplexOrder

namespace ADMM.UnitCircle.Causal

/-- For a square-summable two-block output and a discount in `[0, 1)`,
the causal feedback pairing equals the sum of the Fourier time supplies of the
bilateral zero-state signals, one for each physical coordinate. -/
theorem pairedSupply_feedback_eq_sum_timeSupply {m ℓ : ℕ} (c : LagWeights ℓ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (γ : ℝ)
    (y : ℕ → BlockVector m) (hy : Memℓp y 2) :
    pairedSupply c α (feedbackOperator α γ y) y
      (feedbackOperator_memℓp hα0 hα1 γ y hy) hy =
      ∑ a : Fin m, Fourier.timeSupply c α γ (zeroStateSignals hα0 hα1 y hy a) := by
  unfold pairedSupply Fourier.timeSupply
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [zeroStateSignals_normal, zeroStateSignals_point]

/-- For a discount in `[0, 1)`, a positive semidefinite unit-circle supply symbol
after subtraction of the margin `c₀ * (Complex.normSq (delaySymbol α z) + 1 - α)`
implies that the causal feedback supply is at most `-(c₀ * (1 - α) / 6)`
times the square-summable output’s coordinate energy. -/
theorem pairedSupply_feedback_le_neg_energy {m ℓ : ℕ} (c : LagWeights ℓ)
    {α γ c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hc₀ : 0 < c₀)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 →
      (supplySymbol c α γ z -
        ((c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (y : ℕ → BlockVector m) (hy : Memℓp y 2) :
    pairedSupply c α (feedbackOperator α γ y) y
      (feedbackOperator_memℓp hα0 hα1 γ y hy) hy ≤
      -(c₀ * (1 - α) / 6) * coordinateEnergy y hy := by
  rw [pairedSupply_feedback_eq_sum_timeSupply c hα0 hα1 γ y hy]
  calc
    _ ≤ ∑ a : Fin m, -(c₀ * (1 - α) / 6) *
        (‖coordinateLp y hy 0 a‖ ^ 2 + ‖coordinateLp y hy 1 a‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [zeroStateSignals_point] using Fourier.discounted_separation c hα0 hα1 hc₀ hQ
        (zeroStateSignals hα0 hα1 y hy a)
    _ = _ := by
      simp only [coordinateEnergy, Fin.sum_univ_two, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]

end ADMM.UnitCircle.Causal
