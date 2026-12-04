module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov bounds on finite base LALM prefixes

A finite-prefix certificate records bounds on the initial and terminal
Lyapunov values and a descent inequality with squared base steps and
two adjacent squared estimator errors. Telescoping bounds the terminal
value by the initial value plus accumulated error, and bounds the
positive-index step energy by the potential gap and accumulated error.

With a radius bound on step zero, the step-energy bound extends to
the whole prefix.
-/

public section

open scoped BigOperators NNReal

namespace LALM.Base

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {params : LALM.Parameters h x₀ multiplier₀}

/-- Finite-prefix data for base Lyapunov descent. The rank sequence satisfies
initial and terminal bounds and a descent inequality involving squared base
steps and two adjacent squared clipped-estimator errors. -/
structure PrefixLyapunovData (N : ℕ) where
  /-- The finite Lyapunov rank at each prefix index. -/
  lyapunov : ℕ → ℝ
  /-- The squared base-step energy at each prefix index. -/
  stepEnergy : ℕ → ℝ
  /-- The squared clipped-estimator error at each prefix index. -/
  errorEnergy : ℕ → ℝ
  /-- The initial rank is bounded by the deterministic allowance. -/
  lyapunov_one_le_initial :
    lyapunov 1 ≤ LALM.Base.initialPotentialBound h params
  /-- The terminal rank has the uniform lower bound. -/
  lyapunov_lower_le_terminal :
    LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho ≤ lyapunov N
  /-- Every positive transition satisfies the one-step descent inequality. -/
  descent :
    ∀ {k : ℕ}, 1 ≤ k → k < N →
      lyapunov (k + 1) ≤ lyapunov k -
          (params.beta / 4) * stepEnergy k +
        LALM.Base.lyapunovErrorConstant h params *
          (errorEnergy k + errorEnergy (k - 1))

namespace PrefixLyapunovData

variable {N : ℕ}
variable (data : PrefixLyapunovData (h := h) (params := params) N)

/-- Restrict the Lyapunov certificate to an earlier horizon whose terminal rank
satisfies the uniform lower bound, keeping the same rank and energy sequences. -/
def restrict (M : ℕ) (hMN : M ≤ N)
    (hterminal :
      LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho ≤
        data.lyapunov M) :
    PrefixLyapunovData (h := h) (params := params) M where
  lyapunov := data.lyapunov
  stepEnergy := data.stepEnergy
  errorEnergy := data.errorEnergy
  lyapunov_one_le_initial := data.lyapunov_one_le_initial
  lyapunov_lower_le_terminal := hterminal
  descent hk hkM := data.descent hk (hkM.trans_le hMN)

/-- For a nonempty prefix with nonnegative errors, the Lyapunov telescope bounds
scaled positive-index step energy by the initial rank gap and twice the weighted
prefix error energy. -/
theorem sum_stepEnergy_pos_le
    (hN : 1 ≤ N)
    (herror_nonneg : ∀ k < N, 0 ≤ data.errorEnergy k) :
    (params.beta / 4) * (∑ k ∈ Finset.Ico 1 N, data.stepEnergy k) ≤
      data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho +
        2 * LALM.Base.lyapunovErrorConstant h params *
          ∑ k ∈ Finset.range N, data.errorEnergy k := by
  have hdescent :
      (∑ k ∈ Finset.Ico 1 N, (params.beta / 4) * data.stepEnergy k) ≤
        ∑ k ∈ Finset.Ico 1 N,
          ((data.lyapunov k - data.lyapunov (k + 1)) +
            LALM.Base.lyapunovErrorConstant h params *
              (data.errorEnergy k + data.errorEnergy (k - 1))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Ico.mp hk
    have hstep := data.descent hkBounds.1 hkBounds.2
    linarith
  have hendpointLeft : 1 + (N - 1) = N := by omega
  have hendpointRight : N - 1 + 1 = N := by omega
  have htelescope :
      (∑ k ∈ Finset.Ico 1 N,
          (data.lyapunov k - data.lyapunov (k + 1))) =
        data.lyapunov 1 - data.lyapunov N := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hendpointRight] using
      (Finset.sum_range_sub' (fun k ↦ data.lyapunov (k + 1)) (N - 1))
  have hcurrentSubset : Finset.Ico 1 N ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hcurrentErrors :
      (∑ k ∈ Finset.Ico 1 N, data.errorEnergy k) ≤
        ∑ k ∈ Finset.range N, data.errorEnergy k :=
    Finset.sum_le_sum_of_subset_of_nonneg hcurrentSubset
      (fun k hkRange _hkIco ↦ herror_nonneg k (Finset.mem_range.mp hkRange))
  have hpreviousErrorEq :
      (∑ k ∈ Finset.Ico 1 N, data.errorEnergy (k - 1)) =
        ∑ j ∈ Finset.range (N - 1), data.errorEnergy j := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hindex : 1 + j - 1 = j := by omega
    rw [hindex]
  have hpreviousSubset : Finset.range (N - 1) ⊆ Finset.range N := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hpreviousErrors :
      (∑ k ∈ Finset.Ico 1 N, data.errorEnergy (k - 1)) ≤
        ∑ k ∈ Finset.range N, data.errorEnergy k := by
    rw [hpreviousErrorEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpreviousSubset
      (fun k hkLong _hkShort ↦ herror_nonneg k (Finset.mem_range.mp hkLong))
  have hadjacentErrors :
      (∑ k ∈ Finset.Ico 1 N,
          (data.errorEnergy k + data.errorEnergy (k - 1))) ≤
        2 * ∑ k ∈ Finset.range N, data.errorEnergy k := by
    rw [Finset.sum_add_distrib]
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htelescope,
    ← Finset.mul_sum] at hdescent
  have herrorCoefficientNonneg :
      0 ≤ LALM.Base.lyapunovErrorConstant h params := by
    rw [LALM.Base.lyapunovErrorConstant_def,
      LALM.multiplierErrorConstant_def]
    positivity
  have herrorContribution :=
    mul_le_mul_of_nonneg_left hadjacentErrors herrorCoefficientNonneg
  nlinarith [hdescent, data.lyapunov_lower_le_terminal,
    hcurrentErrors, hpreviousErrors, herrorContribution]

/-- On a nonempty prefix with nonnegative step and error energies, adjacent-error
descent bounds the terminal Lyapunov rank by the initial rank plus twice the
weighted prefix error energy. -/
theorem terminal_le_initial_plus_error
    (hN : 1 ≤ N)
    (hstep_nonneg : ∀ k < N, 0 ≤ data.stepEnergy k)
    (herror_nonneg : ∀ k < N, 0 ≤ data.errorEnergy k) :
    data.lyapunov N ≤ data.lyapunov 1 +
      2 * LALM.Base.lyapunovErrorConstant h params *
        ∑ k ∈ Finset.range N, data.errorEnergy k := by
  have hdescent :
      (∑ k ∈ Finset.Ico 1 N,
          -(LALM.Base.lyapunovErrorConstant h params *
            (data.errorEnergy k + data.errorEnergy (k - 1)))) ≤
        ∑ k ∈ Finset.Ico 1 N,
          (data.lyapunov k - data.lyapunov (k + 1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkBounds := Finset.mem_Ico.mp hk
    have hstep := hstep_nonneg k (by omega)
    have hterm := data.descent hkBounds.1 hkBounds.2
    have hcoefficient : (0 : ℝ) ≤ params.beta / 4 := by positivity
    have hnonnegative :
        0 ≤ (params.beta / 4) * data.stepEnergy k :=
      mul_nonneg hcoefficient hstep
    linarith
  have htelescope :
      (∑ k ∈ Finset.Ico 1 N,
          (data.lyapunov k - data.lyapunov (k + 1))) =
        data.lyapunov 1 - data.lyapunov N := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hendpoint : N - 1 + 1 = N := by omega
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpoint] using
      (Finset.sum_range_sub' (fun k ↦ data.lyapunov (k + 1)) (N - 1))
  have hcurrentSubset : Finset.Ico 1 N ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hcurrentErrors :
      (∑ k ∈ Finset.Ico 1 N, data.errorEnergy k) ≤
        ∑ k ∈ Finset.range N, data.errorEnergy k :=
    Finset.sum_le_sum_of_subset_of_nonneg hcurrentSubset
      (fun k hkRange _hkIco ↦ herror_nonneg k (Finset.mem_range.mp hkRange))
  have hpreviousErrorEq :
      (∑ k ∈ Finset.Ico 1 N, data.errorEnergy (k - 1)) =
        ∑ k ∈ Finset.range (N - 1), data.errorEnergy k := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hindex : 1 + k - 1 = k := by omega
    rw [hindex]
  have hpreviousSubset : Finset.range (N - 1) ⊆ Finset.range N := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have hpreviousErrors :
      (∑ k ∈ Finset.Ico 1 N, data.errorEnergy (k - 1)) ≤
        ∑ k ∈ Finset.range N, data.errorEnergy k := by
    rw [hpreviousErrorEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpreviousSubset
      (fun k hkLong _hkShort ↦ herror_nonneg k (Finset.mem_range.mp hkLong))
  have hadjacentErrors :
      (∑ k ∈ Finset.Ico 1 N,
          (data.errorEnergy k + data.errorEnergy (k - 1))) ≤
        2 * ∑ k ∈ Finset.range N, data.errorEnergy k := by
    rw [Finset.sum_add_distrib]
    linarith
  rw [Finset.sum_neg_distrib, htelescope] at hdescent
  have hcoefficientNonneg :
      0 ≤ LALM.Base.lyapunovErrorConstant h params := by
    rw [LALM.Base.lyapunovErrorConstant_def,
      LALM.multiplierErrorConstant_def]
    positivity
  have herrorContribution :=
    mul_le_mul_of_nonneg_left hadjacentErrors hcoefficientNonneg
  have hterminal :
      data.lyapunov N - data.lyapunov 1 ≤
        ∑ k ∈ Finset.Ico 1 N,
          LALM.Base.lyapunovErrorConstant h params *
            (data.errorEnergy k + data.errorEnergy (k - 1)) := by
    linarith [hdescent]
  have herrorContribution' :
      (∑ k ∈ Finset.Ico 1 N,
          LALM.Base.lyapunovErrorConstant h params *
            (data.errorEnergy k + data.errorEnergy (k - 1))) ≤
        2 * LALM.Base.lyapunovErrorConstant h params *
          ∑ k ∈ Finset.range N, data.errorEnergy k := by
    calc
      (∑ k ∈ Finset.Ico 1 N,
          LALM.Base.lyapunovErrorConstant h params *
            (data.errorEnergy k + data.errorEnergy (k - 1))) =
          LALM.Base.lyapunovErrorConstant h params *
            ∑ k ∈ Finset.Ico 1 N,
              (data.errorEnergy k + data.errorEnergy (k - 1)) := by
        rw [Finset.mul_sum]
      _ ≤ LALM.Base.lyapunovErrorConstant h params *
          (2 * ∑ k ∈ Finset.range N, data.errorEnergy k) :=
        herrorContribution
      _ = 2 * LALM.Base.lyapunovErrorConstant h params *
          ∑ k ∈ Finset.range N, data.errorEnergy k := by ring
  nlinarith [hterminal, herrorContribution']

/-- For a nonempty prefix with nonnegative errors, bounding step zero by the
squared localization radius gives the total base-step energy bound with the
deterministic initial allowance and error coefficient. -/
theorem sum_stepEnergy_le
    (hN : 1 ≤ N)
    (herror_nonneg : ∀ k < N, 0 ≤ data.errorEnergy k)
    (hzero : data.stepEnergy 0 ≤ (params.delta : ℝ) ^ 2) :
    ∑ k ∈ Finset.range N, data.stepEnergy k ≤
      LALM.Base.initialStepBound h params +
        LALM.Base.errorStepConstant h params *
          ∑ k ∈ Finset.range N, data.errorEnergy k := by
  have hpos := data.sum_stepEnergy_pos_le hN herror_nonneg
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hscale : 0 ≤ 4 / (params.beta : ℝ) := by positivity
  have hscaled :
      (∑ k ∈ Finset.Ico 1 N, data.stepEnergy k) ≤
        4 * (data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
            params.beta +
          (8 * LALM.Base.lyapunovErrorConstant h params /
            params.beta) * ∑ k ∈ Finset.range N, data.errorEnergy k := by
    calc
      (∑ k ∈ Finset.Ico 1 N, data.stepEnergy k) =
          (4 / params.beta) *
            ((params.beta / 4) *
              ∑ k ∈ Finset.Ico 1 N, data.stepEnergy k) := by
        field_simp [hbeta.ne']
      _ ≤ (4 / params.beta) *
          (data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho +
            2 * LALM.Base.lyapunovErrorConstant h params *
              ∑ k ∈ Finset.range N, data.errorEnergy k) :=
        mul_le_mul_of_nonneg_left hpos hscale
      _ = 4 * (data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
            params.beta +
          (8 * LALM.Base.lyapunovErrorConstant h params /
            params.beta) * ∑ k ∈ Finset.range N, data.errorEnergy k := by
        ring
  have hgap := sub_le_sub_right data.lyapunov_one_le_initial
    (LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)
  have hgapScaled := mul_le_mul_of_nonneg_left hgap hscale
  have hgapNormalized :
      4 * (data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
          params.beta ≤
        4 * (LALM.Base.initialPotentialBound h params -
          LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta := by
    calc
      4 * (data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
          params.beta =
          (4 / params.beta) *
            (data.lyapunov 1 - LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) := by ring
      _ ≤ (4 / params.beta) *
          (LALM.Base.initialPotentialBound h params -
            LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) := hgapScaled
      _ = 4 * (LALM.Base.initialPotentialBound h params -
          LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta := by ring
  have hdecomposition :
      (∑ k ∈ Finset.range N, data.stepEnergy k) = data.stepEnergy 0 +
        ∑ k ∈ Finset.Ico 1 N, data.stepEnergy k := by
    rw [Finset.sum_Ico_eq_sub _ hN]
    simp
  rw [hdecomposition,
    LALM.Base.initialStepBound_def,
    LALM.Base.errorStepConstant_def]
  linarith [hscaled, hgapNormalized, hzero]

end PrefixLyapunovData

end LALM.Base

end
