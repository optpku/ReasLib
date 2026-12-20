/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Order.Lattice
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Distributions of finite sample extrema

This module defines the pointwise maximum and minimum of a finite nonempty family
of real random variables. For independent variables, the CDF of the maximum is
the product of the marginal CDFs. The probability that the minimum exceeds a
threshold is the product of the marginal probabilities of exceeding it.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {ι : Type v} [Fintype ι] [Nonempty ι]

/-- The pointwise maximum of a finite nonempty family of real-valued random variables. -/
@[expose]
noncomputable def sampleMaximum (X : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)

/-- The pointwise minimum of a finite nonempty family of real-valued random variables. -/
@[expose]
noncomputable def sampleMinimum (X : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i ω)

/-- The maximum of the coordinates of a real vector indexed by a finite nonempty type. -/
private noncomputable def maxCoord : (ι → ℝ) → ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ fun y : ι → ℝ ↦ y i

/-- The minimum of the coordinates of a real vector indexed by a finite nonempty type. -/
private noncomputable def minCoord : (ι → ℝ) → ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ fun y : ι → ℝ ↦ y i

/-- The coordinate maximum is at most `x` exactly on the closed lower orthant at `x`. -/
private theorem sampleMaximum_preimage_Iic (x : ℝ) :
    (maxCoord (ι := ι)) ⁻¹' Set.Iic x =
      (Set.univ : Set ι).pi (fun _ ↦ Set.Iic x) := by
  ext y
  simp [maxCoord, Finset.sup'_le_iff, Pi.le_def]

/-- The coordinate minimum is strictly above `x` exactly on the open upper orthant at `x`. -/
private theorem sampleMinimum_preimage_Ioi (x : ℝ) :
    (minCoord (ι := ι)) ⁻¹' Set.Ioi x =
      (Set.univ : Set ι).pi (fun _ ↦ Set.Ioi x) := by
  ext y
  simp [minCoord, Finset.lt_inf'_iff]

/-- The minimum of the coordinates is measurable on the finite real product. -/
private theorem measurable_minCoord : Measurable (minCoord (ι := ι)) := by
  exact Finset.measurable_sup' (α := OrderDual ℝ) Finset.univ_nonempty
    fun i _ ↦ (measurable_pi_apply i : Measurable fun y : ι → ℝ ↦ y i)

variable [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}

/-- The pointwise minimum of a finite nonempty family of almost-everywhere measurable real
functions is almost-everywhere measurable. -/
theorem aemeasurable_sampleMinimum (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (sampleMinimum X) P := by
  change AEMeasurable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i ω)) P
  simpa [Function.comp_def, minCoord] using
    measurable_minCoord.comp_aemeasurable (AEMeasurable.of_eval hX)

/-- The CDF of the maximum of a finite nonempty family of independent real random variables
equals the product of their marginal CDFs at each threshold `x`. -/
theorem cdf_map_sampleMaximum_eq_prod {μ : ι → Measure ℝ}
    (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) (μ i) P) (x : ℝ) :
    cdf (P.map (sampleMaximum X)) x = ∏ i, cdf (μ i) x := by
  have hMeas : Measurable (maxCoord (ι := ι)) :=
    Finset.measurable_sup' Finset.univ_nonempty
      fun i _ ↦ (measurable_pi_apply i : Measurable fun y : ι → ℝ ↦ y i)
  have hCoord : HasLaw (maxCoord (ι := ι)) ((Measure.pi μ).map maxCoord) (Measure.pi μ) :=
    ⟨hMeas.aemeasurable, rfl⟩
  have hMax : HasLaw (sampleMaximum X) ((Measure.pi μ).map maxCoord) P := by
    change HasLaw (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) _ _
    simpa [Function.comp_def, maxCoord] using
      hCoord.comp (h_indep.hasLaw_pi h_law)
  have hP := h_indep.isProbabilityMeasure
  have hMarginal (i : ι) := (h_law i).isProbabilityMeasure_iff.mp hP
  have hSigma (i : ι) : SigmaFinite (μ i) :=
    @IsFiniteMeasure.toSigmaFinite _ _ (μ i) ⟨by rw [(hMarginal i).measure_univ]; exact ENNReal.one_lt_top⟩
  have hMap := @Measure.isProbabilityMeasure_map _ _ _ _ _ hP _ hMax.aemeasurable
  rw [@cdf_eq_real _ hMap x, hMax.map_eq, Measure.real_def,
    Measure.map_apply hMeas measurableSet_Iic, sampleMaximum_preimage_Iic,
    @Measure.pi_pi _ _ _ _ μ hSigma, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (@cdf_eq_real _ (hMarginal i) x).symm

/-- The probability that the minimum of a finite nonempty family of independent real random
variables is strictly above `x` equals the product of the marginal probabilities above `x`. -/
theorem measureReal_map_sampleMinimum_Ioi_eq_prod {μ : ι → Measure ℝ}
    (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) (μ i) P) (x : ℝ) :
    (P.map (sampleMinimum X)).real (Set.Ioi x) = ∏ i, (μ i).real (Set.Ioi x) := by
  have hCoord : HasLaw (minCoord (ι := ι)) ((Measure.pi μ).map minCoord) (Measure.pi μ) :=
    ⟨measurable_minCoord.aemeasurable, rfl⟩
  have hMin : HasLaw (sampleMinimum X) ((Measure.pi μ).map minCoord) P := by
    change HasLaw (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i ω)) _ _
    simpa [Function.comp_def, minCoord] using
      hCoord.comp (h_indep.hasLaw_pi h_law)
  have hP := h_indep.isProbabilityMeasure
  have hMarginal (i : ι) := (h_law i).isProbabilityMeasure_iff.mp hP
  have hSigma (i : ι) : SigmaFinite (μ i) :=
    @IsFiniteMeasure.toSigmaFinite _ _ (μ i) ⟨by rw [(hMarginal i).measure_univ]; exact ENNReal.one_lt_top⟩
  simp only [hMin.map_eq, Measure.real_def, Measure.map_apply measurable_minCoord measurableSet_Ioi,
    sampleMinimum_preimage_Ioi, @Measure.pi_pi _ _ _ _ μ hSigma, ENNReal.toReal_prod]

end ProbabilityTheory
