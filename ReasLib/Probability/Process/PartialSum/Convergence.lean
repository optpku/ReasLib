/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import ReasLib.Probability.Process.PartialSum

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import ReasLib.Probability.Process.PartialSum.Filtration

/-!
# Partial sums with eventually zero increments

An eventually zero real sequence has eventually constant partial sums,
so division by the square root of the number of terms gives a sequence
tending to zero. Under a finite measure, summability of the masses of
the nonzero-increment events gives this pathwise behavior almost surely
by Borel–Cantelli. For measurable increments the normalized partial
sums therefore converge to zero in measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 7 and 15
  (applications to almost sure convergence and central limit examples).
-/

open Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory

/-- Once a real sequence is eventually zero, its partial sums stabilize
after the last nonzero coordinate. -/
public lemma partialSumCoordinateProcess_eventually_constant
    (ω : ℕ → ℝ) (hω : ∀ᶠ n in atTop, ω n = 0) :
    ∃ N : ℕ, (fun n ↦ partialSum coordinateProcess n ω) =ᶠ[atTop]
      fun _ ↦ partialSum coordinateProcess N ω := by
  -- Proof comment: every tail block `Ico N n` vanishes once all later coordinates are zero.
  rcases Filter.eventually_atTop.1 hω with ⟨N, hN⟩
  refine ⟨N, Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
  have htail :
      ∑ i ∈ Finset.Ico N n, coordinateProcess i ω = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact hN i (Finset.mem_Ico.1 hi).1
  have hdiff := partialSum_sub_eq_sum_Ico coordinateProcess hn ω
  have hEq : partialSum coordinateProcess n ω - partialSum coordinateProcess N ω = 0 := by
    simpa [htail] using hdiff
  exact sub_eq_zero.mp hEq

/-- If a real sequence is eventually zero, then its `√n`-normalized
partial sums tend to `0`. -/
public theorem tendsto_inv_sqrt_mul_partialSum_of_eventually_zero
    (ω : ℕ → ℝ) (hω : ∀ᶠ n in atTop, ω n = 0) :
    Tendsto
      (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * partialSum coordinateProcess n ω)
      atTop (𝓝 0) := by
  -- Proof comment: the stabilized partial sum is a constant, and the prefactor `(√n)⁻¹` tends to
  -- `0`.
  rcases partialSumCoordinateProcess_eventually_constant ω hω with ⟨N, hN⟩
  let c : ℝ := partialSum coordinateProcess N ω
  have hinv :
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    have hsqrt :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hsqrt
  have hconst :
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * c) atTop (𝓝 0) := by
    simpa [c, zero_mul] using hinv.mul_const c
  have heq :
      (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * partialSum coordinateProcess n ω) =ᶠ[atTop]
        fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * c := by
    filter_upwards [hN] with n hn
    simp [c, hn]
  exact Tendsto.congr' heq.symm hconst

/-- Under a finite measure, if the nonzero-coordinate events have summable masses, the real
process's `√n`-normalized partial sums converge in measure to zero. -/
public theorem tendstoInMeasure_inv_sqrt_mul_partialSum_of_tsum_ne_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ_meas : ∀ n, Measurable (Z n))
    (hsum : (∑' n, P {ω | Z n ω ≠ 0}) ≠ ⊤) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * partialSum Z n ω) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((partialSum_measurable Z hZ_meas n).const_mul _).aestronglyMeasurable) ?_
  -- Borel–Cantelli makes each sample path eventually zero almost surely.
  filter_upwards [ae_eventually_notMem (μ := P) (s := fun n ↦ {ω | Z n ω ≠ 0}) hsum]
    with ω hω
  have hz : ∀ᶠ n in atTop, Z n ω = 0 := by
    filter_upwards [hω] with n hn
    simpa using hn
  simpa [partialSum, coordinateProcess] using
    tendsto_inv_sqrt_mul_partialSum_of_eventually_zero (fun k ↦ Z k ω) hz

end ProbabilityTheory
