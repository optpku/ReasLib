/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.VagueConvergence
public import Mathlib.Topology.Compactification.OnePoint.Basic
import ReasLib.Topology.Compactification.OnePoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Vague sequential compactness of subprobability measures

On a locally compact separable metric space with its Borel σ-algebra, the
finite measures of mass at most one form a sequentially compact set in the
vague topology on Radon measures. The proof adds the missing mass at infinity
in the one-point compactification and extracts a weakly convergent subsequence
there. Compactly supported continuous tests extend by zero at infinity, so
restricting the limit back to the original space gives vague convergence.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

public section

open Filter MeasureTheory.IsRadonMeasure Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal

universe u

namespace MeasureTheory.FiniteMeasure

variable {E : Type u} [MetricSpace E]

/-- Extend a compactly supported continuous test by zero to the
one-point compactification. -/
private noncomputable def onePointTestExtension (f : C_c(E, ℝ)) : C(OnePoint E, ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    -- Proof comment: compact support means the test tends to `0` along the cocompact filter.
    rw [Filter.coclosedCompact_eq_cocompact]
    simpa using f.hasCompactSupport.is_zero_at_infty

/-- The zero extension agrees with the original test on `E`. -/
@[simp] private theorem onePointTestExtension_coe (f : C_c(E, ℝ)) (x : E) :
    onePointTestExtension f x = f x :=
  rfl

/-- The zero extension vanishes at the point at infinity. -/
@[simp] private theorem onePointTestExtension_infty (f : C_c(E, ℝ)) :
    onePointTestExtension f OnePoint.infty = 0 :=
  rfl

/-- The zero extension vanishes off the embedded copy of `E`. -/
private theorem onePointTestExtension_eq_zero_offRange
    (f : C_c(E, ℝ)) {z : OnePoint E}
    (hz : z ∉ Set.range ((↑) : E → OnePoint E)) :
    onePointTestExtension f z = 0 := by
  -- Proof comment: outside the range of the canonical embedding, the only point left is `∞`.
  rw [OnePoint.notMem_range_coe_iff] at hz
  rw [hz, onePointTestExtension_infty]

section

variable [MeasurableSpace E] [borelE : BorelSpace E] [MeasurableSpace (OnePoint E)]
  [borelOnePoint : BorelSpace (OnePoint E)]

/-- Push a finite measure to the one-point compactification and place the missing mass at `∞`.
The added mass is zero when the original mass exceeds one. -/
private noncomputable def subProbabilityToOnePointMeasure (μ : FiniteMeasure E) :
    Measure (OnePoint E) :=
  Measure.map ((↑) : E → OnePoint E) (μ : Measure E) +
    ((1 : ℝ≥0∞) - (μ.mass : ℝ≥0∞)) • Measure.dirac (OnePoint.infty : OnePoint E)

include borelE borelOnePoint in
/-- The one-point encoding has total mass `1` once the source mass is
at most `1`. -/
private theorem subProbabilityToOnePointMeasure_univ
    (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    subProbabilityToOnePointMeasure μ Set.univ = 1 := by
  -- Proof comment: evaluate the map and cemetery parts on `univ` and close the resulting
  -- ENNReal identity with the subprobability bound.
  have hμ' : (μ.mass : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast hμ
  rw [subProbabilityToOnePointMeasure, Measure.add_apply,
    Measure.map_apply OnePoint.continuous_coe.measurable MeasurableSet.univ]
  rw [Set.preimage_univ, ← FiniteMeasure.ennreal_mass, Measure.smul_apply,
    Measure.dirac_apply_of_mem (by simp)]
  simpa using add_tsub_cancel_of_le hμ'

include borelE borelOnePoint in
/-- Extend a finite measure of mass at most one to a probability by adding the missing mass at
the point at infinity. -/
private noncomputable def subProbabilityToOnePointProbability
    (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    ProbabilityMeasure (OnePoint E) :=
  ⟨subProbabilityToOnePointMeasure μ, MeasureTheory.isProbabilityMeasure_iff.2
    (subProbabilityToOnePointMeasure_univ μ hμ)⟩

/-- Recover the ambient finite measure by restricting a probability
measure on the one-point compactification back to `E`. -/
private noncomputable def onePointProbabilityToFiniteMeasure
    (Q : ProbabilityMeasure (OnePoint E)) :
    FiniteMeasure E :=
  Q.toFiniteMeasure.comap ((↑) : E → OnePoint E)

omit [MetricSpace E] borelE borelOnePoint in
/-- The recovered finite measure is again a subprobability. -/
private theorem onePointProbabilityToFiniteMeasure_mass_le_one
    (Q : ProbabilityMeasure (OnePoint E)) :
    (onePointProbabilityToFiniteMeasure Q).mass ≤ 1 := by
  -- Proof comment: the recovered finite measure is a comap of the probability measure, so its
  -- mass is bounded by the source mass `1`.
  calc
    (onePointProbabilityToFiniteMeasure Q).mass ≤ Q.toFiniteMeasure.mass := by
      simpa [onePointProbabilityToFiniteMeasure] using
        (FiniteMeasure.mass_comap_le ((↑) : E → OnePoint E) Q.toFiniteMeasure)
    _ = 1 := by simp

include borelE borelOnePoint in
/-- Recovering from the encoded one-point probability measure returns
the original finite measure. -/
private theorem onePointProbabilityToFiniteMeasure_encode
    (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    onePointProbabilityToFiniteMeasure (subProbabilityToOnePointProbability μ hμ) = μ := by
  let hf : MeasurableEmbedding ((↑) : E → OnePoint E) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  apply FiniteMeasure.toMeasure_injective
  ext s hs
  -- Proof comment: comapping the encoded measure along `E ↪ OnePoint E` keeps the pushforward
  -- piece and deletes the cemetery atom because `∞` is not in the image of `E`.
  change Measure.comap ((↑) : E → OnePoint E) (subProbabilityToOnePointMeasure μ) s =
    (μ : Measure E) s
  rw [hf.comap_apply (subProbabilityToOnePointMeasure μ) s, subProbabilityToOnePointMeasure,
    Measure.add_apply,
    Measure.map_apply OnePoint.continuous_coe.measurable (hf.measurableSet_image' hs)]
  rw [OnePoint.coe_injective.preimage_image]
  simp

/-- Bundle the recovered finite measure together with its
subprobability bound. -/
private noncomputable def onePointProbabilityToSubProbability
    (Q : ProbabilityMeasure (OnePoint E)) :
    { μ : FiniteMeasure E | μ.mass ≤ 1 } :=
  ⟨onePointProbabilityToFiniteMeasure Q, onePointProbabilityToFiniteMeasure_mass_le_one Q⟩

include borelE borelOnePoint in
/-- Integrating a zero-extended compactly supported test against the
encoded one-point measure recovers the original integral on `E`. -/
private theorem integral_onePointTestExtension_encode
    (f : C_c(E, ℝ)) (μ : FiniteMeasure E) :
    ∫ z, onePointTestExtension f z ∂(subProbabilityToOnePointMeasure μ) =
      ∫ x, f x ∂(μ : Measure E) := by
  -- Proof comment: split the encoded measure into its pushforward part and its cemetery atom;
  -- the pushforward integral is `integral_map`, while the atom contributes `0` at `∞`.
  let g : BoundedContinuousFunction (OnePoint E) ℝ :=
    BoundedContinuousFunction.mkOfCompact (onePointTestExtension f)
  let hf : MeasurableEmbedding ((↑) : E → OnePoint E) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hIntMap :
      Integrable (onePointTestExtension f) (Measure.map ((↑) : E → OnePoint E) (μ : Measure E)) := by
    change Integrable (⇑g) (Measure.map ((↑) : E → OnePoint E) (μ : Measure E))
    exact g.integrable (μ := Measure.map ((↑) : E → OnePoint E) (μ : Measure E))
  have hIntDirac :
      Integrable (onePointTestExtension f)
        (((1 : ℝ≥0∞) - (μ.mass : ℝ≥0∞)) • Measure.dirac (OnePoint.infty : OnePoint E)) := by
    have hfiniteDirac :
        IsFiniteMeasure
          (((1 : ℝ≥0∞) - (μ.mass : ℝ≥0∞)) • Measure.dirac (OnePoint.infty : OnePoint E)) := by
      refine ⟨?_⟩
      rw [Measure.smul_apply, Measure.dirac_apply_of_mem (by simp)]
      simpa using
        ((tsub_le_self : (1 : ℝ≥0∞) - (μ.mass : ℝ≥0∞) ≤ 1).trans_lt ENNReal.one_lt_top)
    change Integrable (⇑g)
      (((1 : ℝ≥0∞) - (μ.mass : ℝ≥0∞)) • Measure.dirac (OnePoint.infty : OnePoint E))
    exact @BoundedContinuousFunction.integrable _ _ _ _ _ _ _ _ _ _ hfiniteDirac g
  rw [subProbabilityToOnePointMeasure, integral_add_measure hIntMap hIntDirac,
    hf.integral_map, integral_smul_measure, integral_dirac]
  simp

include borelE borelOnePoint in
/-- Integrating a zero-extended compactly supported test against a
probability measure on the one-point compactification only depends on the pulled-back finite
measure on `E`. -/
private theorem integral_onePointTestExtension_recover
    (f : C_c(E, ℝ)) (Q : ProbabilityMeasure (OnePoint E)) :
    ∫ z, onePointTestExtension f z ∂(Q : Measure (OnePoint E)) =
      ∫ x, f x ∂(onePointProbabilityToFiniteMeasure Q : Measure E) := by
  -- Proof comment: first discard the null contribution from the complement of `range coe`,
  -- then identify the restricted measure with the map of the recovered finite measure.
  let hf : MeasurableEmbedding ((↑) : E → OnePoint E) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hrestrict :
      ∫ z, onePointTestExtension f z
          ∂((Q : Measure (OnePoint E)).restrict (Set.range ((↑) : E → OnePoint E))) =
        ∫ z, onePointTestExtension f z ∂(Q : Measure (OnePoint E)) := by
    rw [show ∫ z, onePointTestExtension f z
        ∂((Q : Measure (OnePoint E)).restrict (Set.range ((↑) : E → OnePoint E))) =
          ∫ z in Set.range ((↑) : E → OnePoint E), onePointTestExtension f z
            ∂(Q : Measure (OnePoint E)) by
          rfl]
    rw [← integral_indicator hf.measurableSet_range]
    refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ Set.range ((↑) : E → OnePoint E)
    · simp [hz]
    · simp [hz, onePointTestExtension_eq_zero_offRange (f := f) hz]
  have hmapMeasure :
      Measure.map ((↑) : E → OnePoint E) (onePointProbabilityToFiniteMeasure Q : Measure E) =
        (Q : Measure (OnePoint E)).restrict (Set.range ((↑) : E → OnePoint E)) := by
    -- Proof comment: `map_comap` is exact for the canonical measurable embedding `E ↪ OnePoint E`.
    simpa [onePointProbabilityToFiniteMeasure] using
      (hf.map_comap (Q : Measure (OnePoint E)))
  calc
    ∫ z, onePointTestExtension f z ∂(Q : Measure (OnePoint E)) =
        ∫ z, onePointTestExtension f z
          ∂((Q : Measure (OnePoint E)).restrict (Set.range ((↑) : E → OnePoint E))) := by
          exact hrestrict.symm
    _ =
        ∫ z, onePointTestExtension f z
          ∂Measure.map ((↑) : E → OnePoint E) (onePointProbabilityToFiniteMeasure Q : Measure E) := by
          rw [hmapMeasure.symm]
    _ = ∫ x, onePointTestExtension f (((↑) : E → OnePoint E) x)
          ∂(onePointProbabilityToFiniteMeasure Q : Measure E) := by
          rw [hf.integral_map]
    _ = ∫ x, f x ∂(onePointProbabilityToFiniteMeasure Q : Measure E) := by
          simp

end

variable [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [LocallyCompactSpace E]

/-- On a locally compact separable metric Borel space, the image of the finite measures of
mass at most one in the Radon measure space is sequentially compact for the vague topology. -/
theorem isSeqCompact_subprobability_vague :
    IsSeqCompact (toRadonMeasure '' {μ : FiniteMeasure E | μ.mass ≤ 1}) := by
  intro ρs hρs
  have hrepr :
      ∀ n, ∃ μ : FiniteMeasure E, μ.mass ≤ 1 ∧ toRadonMeasure μ = ρs n := by
    -- Proof comment: unwrap each point of the image set into its finite-measure representative.
    intro n
    rcases hρs n with ⟨μ, hμ, hρn⟩
    exact ⟨μ, hμ, hρn⟩
  choose μs hμs_subprob hμs_eq using hrepr
  -- Add the missing mass at infinity, extract a weakly convergent subsequence, and pull back
  -- the limit. Compactly supported tests extend continuously by zero at infinity.
  -- Local instance justification (defeq pin): the encoding and recovery share the exact Borel σ-algebra of this compactification.
  letI : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  -- Local instance justification (defeq pin): the chosen σ-algebra is definitionally Borel for the given compactification topology.
  letI : BorelSpace (OnePoint E) := ⟨rfl⟩
  let Qs : ℕ → ProbabilityMeasure (OnePoint E) :=
    fun n ↦ subProbabilityToOnePointProbability (μs n) (hμs_subprob n)
  obtain ⟨Q, φ, hφ, hQφ⟩ := SeqCompactSpace.tendsto_subseq Qs
  let ν := onePointProbabilityToSubProbability Q
  let μ : FiniteMeasure E := ν.val
  have hcoord :
      ∀ f : C_c(E, ℝ),
        Tendsto
          (fun n ↦ vagueIntegral f (toRadonMeasure (μs (φ n))))
          atTop
          (𝓝 (vagueIntegral f (toRadonMeasure μ))) := by
    intro f
    let g : BoundedContinuousFunction (OnePoint E) ℝ :=
      BoundedContinuousFunction.mkOfCompact (onePointTestExtension f)
    -- Proof comment: weak convergence on the one-point compactification transfers to vague
    -- convergence on `E` by the encode/recover integral identities for the zero extension.
    have hg :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQφ) g
    change Tendsto (fun n ↦ ∫ x, f x ∂(μs (φ n) : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(onePointProbabilityToFiniteMeasure Q : Measure E)))
    change Tendsto
      (fun n ↦ ∫ z, onePointTestExtension f z ∂(subProbabilityToOnePointMeasure (μs (φ n))))
      atTop (𝓝 (∫ z, onePointTestExtension f z ∂(Q : Measure (OnePoint E)))) at hg
    simpa only [integral_onePointTestExtension_encode, integral_onePointTestExtension_recover]
      using hg
  have hconv :
      Tendsto (fun n ↦ toRadonMeasure (μs (φ n))) atTop (𝓝 (toRadonMeasure μ)) := by
    exact IsRadonMeasure.tendsto_vague_iff.mpr hcoord
  refine ⟨toRadonMeasure μ, ?_, φ, hφ, ?_⟩
  · exact ⟨μ, ν.property, rfl⟩
  · have hseq : (fun n ↦ toRadonMeasure (μs (φ n))) = ρs ∘ φ := by
      funext n
      exact hμs_eq (φ n)
    rw [hseq] at hconv
    exact hconv

end MeasureTheory.FiniteMeasure
