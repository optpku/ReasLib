/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Process.PartitionFiltration
public import ReasLib.MeasureTheory.Function.ConditionalExpectation.Partition

/-!
# Radon–Nikodym derivatives from finite partitions

On a countably generated measurable space, the stagewise approximation to the
Radon–Nikodym derivative is the ratio of the two measures of the partition atom
containing the point. For absolutely continuous probability measures, these
approximations agree almost everywhere with conditional expectations of the
full derivative and with the derivatives of the measures restricted to the
stagewise sigma-algebras. They converge almost everywhere and in `L¹` to the
full derivative.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory
open MeasurableSpace

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
variable {μ ν : Measure Ω}

/-- The finite-atom approximation process for the Radon-Nikodym density: at stage `n`,
the value at `x` is the real value of the quotient of the `ν`-mass and `μ`-mass of the atom
`Zₙ(x)` of the finite partition underlying `countableFiltration Ω n`. -/
noncomputable def countableFiltrationRNDeriv (μ ν : Measure Ω) : ℕ → Ω → ℝ :=
  fun n x ↦ (ν (countablePartitionSet n x) / μ (countablePartitionSet n x)).toReal

/-- At a point `x` of a stage-`n` atom `s`, the approximant equals the real value of
the mass quotient `ν s / μ s`. -/
theorem countableFiltrationRNDeriv_apply_of_mem
    (μ ν : Measure Ω) (n : ℕ) {s : Set Ω} (hs : s ∈ countablePartition Ω n) {x : Ω} (hx : x ∈ s) :
    countableFiltrationRNDeriv μ ν n x = (ν s / μ s).toReal := by
  simp [countableFiltrationRNDeriv, countablePartitionSet_of_mem hs hx]

private theorem countableFiltrationRNDeriv_eq_partitionFormula
    (μ ν : Measure Ω) (n : ℕ) :
    countableFiltrationRNDeriv μ ν n =
      fun x ↦
        ∑' s : countablePartition Ω n,
          (s : Set Ω).indicator (fun _ ↦ (ν (s : Set Ω) / μ (s : Set Ω)).toReal) x := by
  classical
  funext x
  let sx : countablePartition Ω n := ⟨countablePartitionSet n x, countablePartitionSet_mem n x⟩
  rw [tsum_eq_single sx]
  · simp [sx, countableFiltrationRNDeriv, mem_countablePartitionSet]
  · intro s hs_ne
    have hdisj : Disjoint (s : Set Ω) (sx : Set Ω) :=
      disjoint_countablePartition s.prop sx.prop fun h ↦ hs_ne (Subtype.ext h)
    have hx_not_mem : x ∉ (s : Set Ω) := by
      intro hx_mem
      exact hdisj.le_bot ⟨hx_mem, mem_countablePartitionSet n x⟩
    exact Set.indicator_of_notMem hx_not_mem _

private theorem atomRatio_eq_setAverage_rnDeriv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (n : ℕ)
    (s : countablePartition Ω n) :
    (ν (s : Set Ω) / μ (s : Set Ω)).toReal =
      ⨍ x in (s : Set Ω), (ν.rnDeriv μ x).toReal ∂μ := by
  rw [setAverage_eq, Measure.setIntegral_toReal_rnDeriv hνμ, smul_eq_mul, ENNReal.toReal_div]
  exact (div_eq_inv_mul _ _)

private theorem countableFiltrationRNDeriv_eq_partitionAverageFormula
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (n : ℕ) :
    countableFiltrationRNDeriv μ ν n =
      fun x ↦
        ∑' s : countablePartition Ω n,
          (s : Set Ω).indicator
            (fun _ ↦ ⨍ y in (s : Set Ω), (ν.rnDeriv μ y).toReal ∂μ) x := by
  simpa [atomRatio_eq_setAverage_rnDeriv hνμ n] using
    countableFiltrationRNDeriv_eq_partitionFormula μ ν n

/-- For probability measures `ν ≪ μ`, the finite-atom approximation agrees `μ`-almost
everywhere with the conditional expectation of the real Radon-Nikodym density onto the
finite stage `countableFiltration Ω n`. -/
theorem countableFiltrationRNDeriv_ae_eq_condExp
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (n : ℕ) :
    countableFiltrationRNDeriv μ ν n =ᵐ[μ]
      μ[fun x ↦ (ν.rnDeriv μ x).toReal | countableFiltration Ω n] := by
  let g : Ω → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have h_partition :
      μ[g | countableFiltration Ω n] =ᵐ[μ]
        fun x ↦
          ∑' s : countablePartition Ω n,
            (s : Set Ω).indicator (fun _ ↦ ⨍ y in (s : Set Ω), g y ∂μ) x := by
    have h_range :
        Set.range (fun s : countablePartition Ω n ↦ (s : Set Ω)) = countablePartition Ω n := by
      ext s
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.prop, fun hs ↦ ⟨⟨s, hs⟩, rfl⟩⟩
    change μ[g | generateFrom (countablePartition Ω n)] =ᵐ[μ] _
    simpa only [h_range] using
      (condExp_generateFrom_ae_eq_countable_partition_formula
        μ (fun s : countablePartition Ω n ↦ (s : Set Ω))
        (fun s ↦ measurableSet_countablePartition n s.prop)
        (fun s t hst ↦ disjoint_countablePartition s.prop t.prop fun h ↦ hst (Subtype.ext h))
        (by rw [← Set.sUnion_range, h_range, sUnion_countablePartition])
        (show Integrable g μ from Measure.integrable_toReal_rnDeriv))
  rw [countableFiltrationRNDeriv_eq_partitionAverageFormula hνμ n]
  exact h_partition.symm

/-- For probability measures `ν ≪ μ`, the stage-`n` approximant agrees `μ`-almost everywhere
with the real Radon-Nikodym derivative of the measures trimmed to that stage. -/
theorem countableFiltrationRNDeriv_ae_eq_trim
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (n : ℕ) :
    countableFiltrationRNDeriv μ ν n =ᵐ[μ]
      fun x ↦
        (((ν.trim ((countableFiltration Ω).le n)).rnDeriv
          (μ.trim ((countableFiltration Ω).le n)) x).toReal) := by
  exact
    (countableFiltrationRNDeriv_ae_eq_condExp hνμ n).trans
      (ae_eq_of_ae_eq_trim
        (toReal_rnDeriv_trim ((countableFiltration Ω).le n) hνμ)).symm

/-- For probability measures `ν ≪ μ` on a countably generated measurable space, the
finite-partition density process converges `μ`-almost surely to the real Radon-Nikodym
density `dν/dμ`. -/
theorem ae_tendsto_countableFiltrationRNDeriv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ countableFiltrationRNDeriv μ ν n x) atTop
        (nhds ((ν.rnDeriv μ x).toReal)) := by
  have h_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  have h_meas :
      StronglyMeasurable[⨆ n, countableFiltration Ω n] fun x ↦ (ν.rnDeriv μ x).toReal := by
    rw [iSup_countableFiltration Ω]
    exact (Measure.measurable_rnDeriv ν μ).ennreal_toReal.stronglyMeasurable
  have h_eq :
      ∀ᵐ x ∂μ, ∀ n,
        countableFiltrationRNDeriv μ ν n x =
          μ[fun x ↦ (ν.rnDeriv μ x).toReal | countableFiltration Ω n] x := by
    rw [ae_all_iff]
    intro n
    exact countableFiltrationRNDeriv_ae_eq_condExp hνμ n
  filter_upwards [h_eq, h_int.tendsto_ae_condExp h_meas] with x hx hcond
  rw [show (fun n ↦ countableFiltrationRNDeriv μ ν n x) =
      (fun n ↦ μ[fun y ↦ (ν.rnDeriv μ y).toReal | countableFiltration Ω n] x)
    from funext hx]
  exact hcond

/-- For probability measures `ν ≪ μ`, the finite-partition density process converges in
`L¹(μ)` to the real Radon-Nikodym density. -/
theorem tendsto_eLpNorm_one_countableFiltrationRNDeriv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    Tendsto
      (fun n ↦
        eLpNorm
          (countableFiltrationRNDeriv μ ν n - fun x ↦ (ν.rnDeriv μ x).toReal)
          1 μ)
      atTop (nhds 0) := by
  have h_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  have h_meas :
      StronglyMeasurable[⨆ n, countableFiltration Ω n] fun x ↦ (ν.rnDeriv μ x).toReal := by
    rw [iSup_countableFiltration Ω]
    exact (Measure.measurable_rnDeriv ν μ).ennreal_toReal.stronglyMeasurable
  have h_norm :
      ∀ n,
        eLpNorm
            (countableFiltrationRNDeriv μ ν n - fun x ↦ (ν.rnDeriv μ x).toReal)
            1 μ =
          eLpNorm
            (μ[fun x ↦ (ν.rnDeriv μ x).toReal | countableFiltration Ω n] -
              fun x ↦ (ν.rnDeriv μ x).toReal)
            1 μ := by
    intro n
    refine eLpNorm_congr_ae ?_
    filter_upwards
      [countableFiltrationRNDeriv_ae_eq_condExp hνμ n] with x hx
    simp [hx]
  rw [funext h_norm]
  exact h_int.tendsto_eLpNorm_condExp h_meas

end MeasureTheory
