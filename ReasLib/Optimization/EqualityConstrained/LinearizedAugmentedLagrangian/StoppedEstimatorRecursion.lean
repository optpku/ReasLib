module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedPrefix
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Data.Finset.BlockPrefixes

/-!
# SPIDER moment recursion for finite stopped attempts

`FiniteStoppedSPIDERRecursion` records integrability of the active raw errors,
a refresh bound given by the batch noise scale, and an update bound that adds a
weighted squared displacement to the preceding error moment. Iterating within
a refresh block bounds the error by the noise scale and the accumulated
displacement moments since that refresh.

Summing over the horizon and using the contraction from clipping bounds the
total estimator error energy by the refresh contribution plus the stopped
base-step energy times the refresh period and the update coefficient.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

namespace LALM.FiniteStopped.StoppedAttemptAnalysis

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The finite SPIDER recursion for the actual stopped attempt gives in-horizon
raw-error integrability, the batch-noise bound at refreshes, and the bound at
other updates by the preceding raw-error moment plus a displacement innovation. -/
structure FiniteStoppedSPIDERRecursion
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    : Prop where
  /-- The raw-error observable is integrable at every charged index. -/
  raw_integrable : ∀ k, k < K →
    Integrable (activeRawGradientErrorIntegrand attempt k) P
  /-- A refresh resets the actual stopped raw-error moment to the batch-noise
  scale. -/
  refresh_bound : ∀ (k : ℕ), k < K → k % Q = 0 →
    activeRawGradientErrorMeanSquare attempt k ≤
      (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ)
  /-- A nonrefresh update bounds the actual stopped raw-error moment by the
  preceding stopped moment and the preceding displacement innovation. -/
  update_bound : ∀ (k : ℕ), k < K → 0 < k → k % Q ≠ 0 →
    activeRawGradientErrorMeanSquare attempt k ≤
      activeRawGradientErrorMeanSquare attempt (k - 1) +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementMeanSquare attempt (k - 1)

/-- Certify the supplied stopped attempt from raw-error integrability within
the horizon, the batch-noise bound at refreshes, and the raw-error moment
bound at each nonrefresh successor in terms of the preceding raw-error and
displacement moments. -/
def FiniteStoppedSPIDERRecursion.certifyOfSuccessorUpdate
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (raw_integrable : ∀ k, k < K →
      Integrable (activeRawGradientErrorIntegrand attempt k) P)
    (refresh_bound : ∀ (k : ℕ), k < K → k % Q = 0 →
      activeRawGradientErrorMeanSquare attempt k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ))
    (successor_update_bound : ∀ (j : ℕ), j + 1 < K → (j + 1) % Q ≠ 0 →
      activeRawGradientErrorMeanSquare attempt (j + 1) ≤
        activeRawGradientErrorMeanSquare attempt j +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activeDisplacementMeanSquare attempt j) :
    {a : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X //
      FiniteStoppedSPIDERRecursion a} := by
  refine ⟨attempt, ⟨raw_integrable, refresh_bound, ?_⟩⟩
  intro k hk hpositive hnonrefresh
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hpositive).elim
  | succ j =>
      simpa only [Nat.add_sub_cancel] using successor_update_bound j hk hnonrefresh

/-- The finite stopped energy coupling combines the canonical stopped-prefix
invariant with the actual state/batch SPIDER moment recursion. -/
structure FiniteStoppedEnergyCoupling
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    : Prop where
  /-- The pathwise localization and multiplier invariant for this attempt. -/
  pathInvariant : FiniteStoppedPrefixInvariant attempt
  /-- The moment recursion for the actual stopped raw-error observable. -/
  spiderRecursion : FiniteStoppedSPIDERRecursion attempt

/-- Certify the supplied stopped attempt from a norm bound on every active
base step, a multiplier bound through the final charged endpoint, and the
SPIDER moment recursion for that attempt. -/
def FiniteStoppedEnergyCoupling.certifyOfActiveStepBound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (step_bound : ∀ (omega : Ω) (k : Fin K),
      attempt.activeAt k.castSucc omega → ‖attempt.baseStep k omega‖ ≤ params.delta)
    (multiplier_bound : ∀ (omega : Ω) (k : Fin (K + 1)),
      k.1 ≤ canonicalPrefixLength attempt omega →
      ‖attempt.multiplier k omega‖ ≤ params.multiplierBound)
    (recursion : FiniteStoppedSPIDERRecursion attempt) :
    {a : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X //
      FiniteStoppedEnergyCoupling a} :=
  ⟨attempt, {
    pathInvariant := FiniteStoppedPrefixInvariant.ofActiveStepBound attempt step_bound
      multiplier_bound
    spiderRecursion := recursion }⟩

/-- The finite stopped prefix invariant gives integrability of the zero-padded
base-step square at every natural index. -/
theorem integrable_activeBaseStepMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (k : ℕ) :
    Integrable (activeBaseStepIntegrand attempt k) P := by
  apply integrable_activeBaseStepIntegrand_of_bound attempt k
  intro hk omega
  exact norm_baseStep_le_of_prefixInvariant attempt invariant ⟨k, hk⟩ omega

/-- The finite stopped prefix invariant gives integrability of the zero-padded
endpoint-displacement square at every natural index. -/
theorem integrable_activeDisplacementMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (k : ℕ) :
    Integrable (activeDisplacementIntegrand attempt k) P := by
  apply integrable_activeDisplacementIntegrand_of_bound attempt k
  intro hk omega
  exact norm_baseStep_le_of_prefixInvariant attempt invariant ⟨k, hk⟩ omega

/-- Under the finite stopped SPIDER recursion the raw error is integrable within
the horizon, and its moment is bounded by the refresh noise scale plus the
weighted displacement moments since the latest refresh. -/
theorem activeRawGradientErrorMeanSquare_le_lastRefresh
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (k : ℕ) (hk : k < K) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k,
              activeDisplacementMeanSquare attempt j := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hrefresh : k % Q = 0
      · refine ⟨recursion.raw_integrable k hk, ?_⟩
        simpa only [hrefresh, Nat.sub_zero, Finset.Ico_self,
          Finset.sum_empty, mul_zero, add_zero] using
          recursion.refresh_bound k hk hrefresh
      · have hkPositive : 0 < k :=
          Nat.pos_of_ne_zero fun hkZero ↦
            hrefresh (by simp only [hkZero, Nat.zero_mod])
        have hkPrev : k - 1 < K := by omega
        have hprevious := ih (k - 1) (by omega) hkPrev
        refine ⟨recursion.raw_integrable k hk, ?_⟩
        have hkPredSucc : k - 1 + 1 = k := by omega
        have hQGtOne : 1 < (Q : ℕ) := by
          have hQPositive : 0 < (Q : ℕ) := Q.pos
          by_contra hnot
          have hQeq : (Q : ℕ) = 1 := by omega
          exact hrefresh (by rw [hQeq, Nat.mod_one])
        have hmodSucc :
            k % Q = ((k - 1) % Q + 1) % Q := by
          conv_lhs => rw [← hkPredSucc]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hQGtOne]
        have hpreviousRemainderSucc : (k - 1) % Q + 1 < Q := by
          have hpreviousModLt : (k - 1) % Q < Q :=
            Nat.mod_lt (k - 1) Q.pos
          by_contra hnot
          have heq : (k - 1) % Q + 1 = Q := by omega
          apply hrefresh
          rw [hmodSucc, heq, Nat.mod_self]
        have hkModSucc : k % Q = (k - 1) % Q + 1 := by
          rw [hmodSucc, Nat.mod_eq_of_lt hpreviousRemainderSucc]
        have hblockStart : k - k % Q = (k - 1) - (k - 1) % Q := by
          omega
        have hstart_le : k - k % Q ≤ k - 1 := by
          have hkModPositive : 0 < k % Q := Nat.pos_of_ne_zero hrefresh
          omega
        have hblockSum :
            (∑ j ∈ Finset.Ico (k - k % Q) k,
                activeDisplacementMeanSquare attempt j) =
              (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  activeDisplacementMeanSquare attempt j) +
                activeDisplacementMeanSquare attempt (k - 1) := by
          calc
            (∑ j ∈ Finset.Ico (k - k % Q) k,
                activeDisplacementMeanSquare attempt j) =
                ∑ j ∈ Finset.Ico (k - k % Q) ((k - 1) + 1),
                  activeDisplacementMeanSquare attempt j := by
                    rw [hkPredSucc]
            _ = (∑ j ∈ Finset.Ico (k - k % Q) (k - 1),
                  activeDisplacementMeanSquare attempt j) +
                activeDisplacementMeanSquare attempt (k - 1) :=
              Finset.sum_Ico_succ_top hstart_le
                (activeDisplacementMeanSquare attempt)
            _ = (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  activeDisplacementMeanSquare attempt j) +
                activeDisplacementMeanSquare attempt (k - 1) := by
              rw [hblockStart]
        calc
          activeRawGradientErrorMeanSquare attempt k ≤
              activeRawGradientErrorMeanSquare attempt (k - 1) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  activeDisplacementMeanSquare attempt (k - 1) :=
            recursion.update_bound k hk hkPositive hrefresh
          _ ≤ ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                    activeDisplacementMeanSquare attempt j) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                activeDisplacementMeanSquare attempt (k - 1) :=
            add_le_add hprevious.2 le_rfl
          _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico (k - k % Q) k,
                    activeDisplacementMeanSquare attempt j := by
            rw [hblockSum]
            ring

/-- The stopped SPIDER moment recursion bounds total clipped-error energy by
the horizon times the refresh noise scale plus the period times the update
coefficient times the total base-step energy. -/
theorem stoppedGradientErrorEnergy_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (recursion : FiniteStoppedSPIDERRecursion attempt) :
    stoppedGradientErrorEnergy attempt ≤
      (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
        ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)) *
          stoppedBaseStepEnergy attempt := by
  classical
  have hactiveBound (k : ℕ) (hk : k < K) :
      activeGradientErrorMeanSquare attempt k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k,
              activeDisplacementMeanSquare attempt j := by
    have hraw := activeRawGradientErrorMeanSquare_le_lastRefresh
      attempt recursion k hk
    exact (activeGradientErrorMeanSquare_le_raw attempt k hraw.1).trans hraw.2
  have hblockCount := Finset.sum_blockPrefixes_le
    (fun j ↦ activeDisplacementMeanSquare attempt j)
    (fun j ↦ activeDisplacementMeanSquare_nonneg attempt j) Q K Q.pos
  have hvarianceCoefficient :
      0 ≤ (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) := by
    positivity
  have hblockCoefficient :
      0 ≤ (Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) hvarianceCoefficient
  have hsumBound :
      (∑ k ∈ Finset.range K, activeGradientErrorMeanSquare attempt k) ≤
        (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ k ∈ Finset.range K,
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                activeDisplacementMeanSquare attempt j := by
    calc
      (∑ k ∈ Finset.range K, activeGradientErrorMeanSquare attempt k) ≤
          ∑ k ∈ Finset.range K,
            ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                ∑ j ∈ Finset.Ico (k - k % Q) k,
                  activeDisplacementMeanSquare attempt j) := by
        exact Finset.sum_le_sum fun k hk ↦
          hactiveBound k (Finset.mem_range.mp hk)
      _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              ∑ k ∈ Finset.range K,
                ∑ j ∈ Finset.Ico (k - k % Q) k,
                  activeDisplacementMeanSquare attempt j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Finset.mul_sum]
        ring
  have hdispToBase :
      (∑ k ∈ Finset.range K, activeDisplacementMeanSquare attempt k) =
        stoppedBaseStepEnergy attempt := by
    unfold stoppedBaseStepEnergy
    apply Finset.sum_congr rfl
    intro k hk
    exact activeDisplacementMeanSquare_eq_activeBaseStepMeanSquare attempt k
  unfold stoppedGradientErrorEnergy
  calc
    (∑ k ∈ Finset.range K, activeGradientErrorMeanSquare attempt k) ≤
        (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ((Q : ℝ) * ∑ k ∈ Finset.range K,
              activeDisplacementMeanSquare attempt k) := by
      calc
        _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                ∑ k ∈ Finset.range K,
                  ∑ j ∈ Finset.Ico (k - k % Q) k,
                    activeDisplacementMeanSquare attempt j := hsumBound
        _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                ((Q : ℝ) * ∑ k ∈ Finset.range K,
                  activeDisplacementMeanSquare attempt k) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left hblockCount hvarianceCoefficient) _
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)) *
            stoppedBaseStepEnergy attempt := by
      rw [hdispToBase]
      ring

/-- A finite stopped energy coupling bounds total clipped-error energy by the
horizon times the refresh noise scale plus the period times the update
coefficient times the total base-step energy. -/
theorem FiniteStoppedEnergyCoupling.gradientErrorEnergy_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (coupling : FiniteStoppedEnergyCoupling attempt) :
    stoppedGradientErrorEnergy attempt ≤
      (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
        ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)) *
          stoppedBaseStepEnergy attempt := by
  exact stoppedGradientErrorEnergy_le attempt coupling.spiderRecursion

end LALM.FiniteStopped.StoppedAttemptAnalysis

end
