module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import ReasLib.Probability.HasLaw

public section

open MeasureTheory Set

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]

private theorem measurable_finset_coordinate_map (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (J : Finset ι) :
    Measurable (fun ω ↦ J.restrict (X · ω)) :=
  (Finset.measurable_restrict J).comp (measurable_pi_lambda _ fun i ↦ hX i)

/-- For a coordinatewise measurable real-valued family, the finite-coordinate map
`ω ↦ J.restrict (X · ω)` under `P` has law given by its pushforward of `P`. -/
theorem hasLaw_map_finset_restrict (P : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (J : Finset ι) :
    HasLaw (fun ω ↦ J.restrict (X · ω)) (P.map (fun ω ↦ J.restrict (X · ω))) P :=
  hasLaw_map P (measurable_finset_coordinate_map X hX J)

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

end ProbabilityTheory
