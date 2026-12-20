/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import ReasLib.Probability.Process.PartialSum

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import ReasLib.Probability.Distributions.RareJump
import ReasLib.Probability.Process.PartialSum.Convergence
import ReasLib.Probability.Process.PartialSum.Filtration

/-!
# A convergent independent series with nonsummable variances

An infinite product of rare-jump laws gives independent, centered real random
variables with variance one at every index. The probabilities of nonzero jumps
are summable, so Borel–Cantelli gives almost surely only finitely many nonzero
terms. The partial sums therefore converge almost surely even though the series
of variances diverges.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
-/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology

namespace ProbabilityTheory

/-- Under a probability measure on real sequences, the coordinate variables can be independent,
centered and square-integrable, with almost surely convergent partial sums and nonsummable
variances. The product of rare-jump laws gives unit variance at every index while almost every
path has only finitely many nonzero coordinates. -/
theorem exists_ae_tendsto_partialSum_not_summable_variance :
    ∃ P : ProbabilityMeasure (ℕ → ℝ),
      iIndepFun coordinateProcess P ∧
        (∀ n, MemLp (coordinateProcess n) 2 P) ∧
        (∀ n, P[coordinateProcess n] = 0) ∧
        (∃ Y : (ℕ → ℝ) → ℝ, Measurable Y ∧
          ∀ᵐ ω ∂P.toMeasure,
            Tendsto (fun n ↦ partialSum coordinateProcess n ω) atTop (𝓝 (Y ω))) ∧
        ¬ Summable (fun n ↦ Var[coordinateProcess n; P]) := by
  let P0 : Measure (ℕ → ℝ) := Measure.infinitePi rareJumpLaw
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨P0, inferInstance⟩
  have hcoordLaw : ∀ n, HasLaw (coordinateProcess n) (rareJumpLaw n) P0 := by
    -- Proof comment: each coordinate projection on the infinite product has its prescribed marginal
    -- law via the canonical measure-preserving evaluation map.
    intro n
    simpa [P0, coordinateProcess] using!
      (MeasurePreserving.hasLaw (measurePreserving_eval_infinitePi rareJumpLaw n) :
        HasLaw (Function.eval n) (rareJumpLaw n) P0)
  have hIndep0 : iIndepFun coordinateProcess P0 := by
    -- Proof comment: independence is the standard infinite-product independence of the coordinate
    -- projections specialized to the identity maps on each factor.
    simpa [P0, coordinateProcess] using!
      (iIndepFun_infinitePi (P := rareJumpLaw) (fun _ ↦ measurable_id) :
        iIndepFun (fun i ω ↦ ω i) P0)
  have hcoordIdent : ∀ n, IdentDistrib (coordinateProcess n) id P0 (rareJumpLaw n) := by
    -- Proof comment: the coordinate map and the identity have the same pushforward measure.
    intro n
    refine ⟨(hcoordLaw n).aemeasurable, aemeasurable_id, ?_⟩
    simpa using (hcoordLaw n).map_eq
  have hMemLp0 : ∀ n, MemLp (coordinateProcess n) 2 P0 := by
    -- Proof comment: transport `L²` integrability from the one-dimensional marginal law along the
    -- coordinate projection map.
    intro n
    exact (hcoordIdent n).symm.memLp_snd (rareJumpLaw_moments n).1
  have hCentered0 : ∀ n, P0[coordinateProcess n] = 0 := by
    -- Proof comment: the coordinate expectation equals the marginal expectation, which was already
    -- computed to vanish.
    intro n
    simpa [rareJumpLaw_moments n |>.2.1] using (hcoordLaw n).integral_eq
  have hVar0 : ∀ n, Var[coordinateProcess n; P0] = 1 := by
    -- Proof comment: the coordinate variance is exactly the variance of its marginal law.
    intro n
    simpa [rareJumpLaw_moments n |>.2.2] using (hcoordLaw n).variance_eq
  let A : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | coordinateProcess n ω ≠ 0}
  have hA_prob : ∀ n, P0 (A n) = ENNReal.ofReal (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
    -- Proof comment: rewrite the event through the coordinate map and apply the marginal
    -- computation of the nonzero mass.
    intro n
    have hnonzero_meas : MeasurableSet {x : ℝ | x ≠ 0} := by
      exact (measurableSet_singleton (0 : ℝ)).compl
    calc
      P0 (A n) = (Measure.map (Function.eval n) P0) {x : ℝ | x ≠ 0} := by
        rw [Measure.map_apply (by fun_prop) hnonzero_meas]
        simp [A, coordinateProcess]
      _ = rareJumpLaw n {x : ℝ | x ≠ 0} := by
        simpa [coordinateProcess] using!
          congrArg (fun ν : Measure ℝ => ν {x : ℝ | x ≠ 0}) (hcoordLaw n).map_eq
      _ = ENNReal.ofReal (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
        simpa only [one_div] using rareJumpLaw_nonzero_event n
  have hrare_summable : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
    -- Proof comment: this is the shifted `p`-series with exponent `2`.
    have hsquare : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
      exact Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) 1).2 hsquare
  have hA_tsum_ne_top : (∑' n, P0 (A n)) ≠ ⊤ := by
    -- Borel–Cantelli applies because the nonzero-event masses form a summable series.
    simp_rw [hA_prob]
    exact hrare_summable.tsum_ofReal_lt_top.ne
  have hAe_eventually_zero : ∀ᵐ ω ∂P0, ∀ᶠ n in atTop, ω n = 0 := by
    -- Proof comment: first Borel--Cantelli says that only finitely many nonzero coordinates occur
    -- almost surely.
    filter_upwards
      [MeasureTheory.ae_eventually_notMem (μ := P0) (s := A) hA_tsum_ne_top]
      with ω hω
    filter_upwards [hω] with n hn
    simpa [A, coordinateProcess] using hn
  have hAe_tendsto :
      ∀ᵐ ω ∂P0, ∃ l : ℝ, Tendsto (fun n ↦ partialSum coordinateProcess n ω) atTop (𝓝 l) := by
    -- Proof comment: eventual zeros force the partial sums to stabilize.
    filter_upwards [hAe_eventually_zero] with ω hω
    obtain ⟨N, hconstant⟩ := partialSumCoordinateProcess_eventually_constant ω hω
    exact ⟨partialSum coordinateProcess N ω, tendsto_const_nhds.congr' hconstant.symm⟩
  have hPartialMeas : ∀ n, AEStronglyMeasurable (partialSum coordinateProcess n) P0 := by
    -- Proof comment: each partial sum is a finite sum of measurable coordinate projections.
    intro n
    exact (partialSum_measurable coordinateProcess
      (fun i ↦ measurable_pi_apply i) n).aestronglyMeasurable
  obtain ⟨Y, hY_strong, hY_tendsto⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae hPartialMeas hAe_tendsto
  refine ⟨P, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [P] using hIndep0
  · simpa [P] using hMemLp0
  · simpa [P] using hCentered0
  · refine ⟨Y, hY_strong.measurable, ?_⟩
    simpa [P] using hY_tendsto
  · -- Proof comment: the variance sequence is identically `1`, so it cannot be summable.
    have hnotConst : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      simp [summable_const_iff]
    intro hsum
    exact hnotConst (hsum.congr hVar0)

end ProbabilityTheory
