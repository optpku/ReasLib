/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import ReasLib.Probability.HasLaw

import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Finite-dimensional laws

Restricting a coordinatewise measurable real-valued family to a finite set
of indices gives a joint law by pushforward. The mass of a closed lower orthant
is the probability of the simultaneous coordinate bounds. Under a probability
measure, the resulting joint distribution function takes values in `[0, 1]`.

For a process indexed by nonnegative real times, evaluation at a time tuple
factors through restriction to its finite set of times. The corresponding
pushforward recovers the order and repetitions of the time tuple.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 2 and 21.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]

private theorem measurable_finset_coordinate_map (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (J : Finset ι) :
    Measurable (fun ω ↦ J.restrict (X · ω)) :=
  (Finset.measurable_restrict J).comp (Measurable.of_eval fun i ↦ hX i)

/-- For a coordinatewise measurable real-valued family, the finite-coordinate map
`ω ↦ J.restrict (X · ω)` under `P` has law given by its pushforward of `P`. -/
theorem hasLaw_map_finset_restrict (P : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (J : Finset ι) :
    HasLaw (fun ω ↦ J.restrict (X · ω)) (P.map (fun ω ↦ J.restrict (X · ω))) P :=
  hasLaw_map (measurable_finset_coordinate_map X hX J).aemeasurable

/-- For a coordinatewise measurable real-valued family, the finite-dimensional joint law assigns
a closed lower orthant the same mass that `P` assigns to the event `X j ω ≤ x j` for all `j : J`. -/
theorem map_finset_restrict_apply_Iic (P : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (J : Finset ι) (x : J → ℝ) :
    P.map (fun ω ↦ J.restrict (X · ω)) (Set.Iic x) =
      P (⋂ j : J, X j ⁻¹' Set.Iic (x j)) := by
  have hIic : MeasurableSet (Set.Iic x) := by
    rw [← Set.pi_univ_Iic]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [Measure.map_apply (measurable_finset_coordinate_map X hX J) hIic]
  congr
  ext ω
  change J.restrict (X · ω) ≤ x ↔ _
  simp [Pi.le_def]

/-- For a coordinatewise measurable real-valued family, the joint distribution function at `x`
equals the real-valued `P`-mass of the event `X j ω ≤ x j` for all `j : J`. -/
theorem map_finset_restrict_real_Iic (P : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (J : Finset ι) (x : J → ℝ) :
    (P.map (fun ω ↦ J.restrict (X · ω))).real (Set.Iic x) =
      P.real (⋂ j : J, X j ⁻¹' Set.Iic (x j)) := by
  rw [measureReal_def, map_finset_restrict_apply_Iic P X hX J x, measureReal_def]

/-- Under a probability measure, the joint distribution function of a coordinatewise measurable
real-valued family takes values in the unit interval `[0, 1]`. -/
theorem map_finset_restrict_real_Iic_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (J : Finset ι) (x : J → ℝ) :
    (P.map (fun ω ↦ J.restrict (X · ω))).real (Set.Iic x) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [map_finset_restrict_real_Iic P X hX J x]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

section Evaluation

universe w

variable {E : Type w}

/-- The finite-dimensional evaluation map of a process at the time tuple `times`. -/
@[expose] def finiteDimensionalEvaluation {Ω : Type*} (X : NNReal → Ω → E) {k : ℕ}
    (times : Fin k → NNReal) : Ω → Fin k → E :=
  fun ω i ↦ X (times i) ω

/-- The ordered evaluation along `times` factors through restriction
to the finite set of times appearing in the tuple. -/
theorem finiteDimensionalEvaluation_eq_restrict_comp {Ω : Type*}
    (X : NNReal → Ω → E) {k : ℕ} (times : Fin k → NNReal) :
    finiteDimensionalEvaluation X times =
      (fun x : (Finset.univ.image times) → E ↦
        fun i ↦ x ⟨times i, Finset.mem_image_of_mem times (Finset.mem_univ i)⟩) ∘
        fun ω ↦ (Finset.univ.image times).restrict (X · ω) := by
  funext ω i
  simp [finiteDimensionalEvaluation]

/-- For a coordinatewise almost everywhere measurable process, the ordered tuple law along
`times` is the pushforward of the restriction law by the map that restores tuple order and
repetitions. -/
theorem map_finiteDimensionalEvaluation_eq_map_map_restrict {Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure Ω) (X : NNReal → Ω → E)
    (hX : ∀ t, AEMeasurable (X t) μ) {k : ℕ} (times : Fin k → NNReal) :
    μ.map (finiteDimensionalEvaluation X times) =
      (μ.map (fun ω ↦ (Finset.univ.image times).restrict (X · ω))).map
        (fun x : (Finset.univ.image times) → E ↦
          fun i ↦ x ⟨times i, Finset.mem_image_of_mem times (Finset.mem_univ i)⟩) := by
  rw [finiteDimensionalEvaluation_eq_restrict_comp]
  symm
  refine AEMeasurable.map_map_of_aemeasurable ?_ ?_
  · have hreadout : Measurable (fun (x : (Finset.univ.image times) → E) (i : Fin k) ↦
        x ⟨times i, Finset.mem_image_of_mem times (Finset.mem_univ i)⟩) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    exact hreadout.aemeasurable
  · exact AEMeasurable.of_eval fun t ↦ hX t

end Evaluation

end ProbabilityTheory
