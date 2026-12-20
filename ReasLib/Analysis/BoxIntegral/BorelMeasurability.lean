/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.BoxIntegral.Riemann
import ReasLib.MeasureTheory.Measure.Lebesgue.CantorSet
import ReasLib.MeasureTheory.MeasurableSpace.Cardinality
import Mathlib.Tactic.FunProp

/-!
# A Riemann-integrable function that fails Borel measurability

The indicator of a non-Borel subset of the Cantor set is Riemann integrable
on `[0, 1]`. The subset has null closure because the Cantor set is closed and
has measure zero. The indicator restricted to the closed interval fails Borel
measurability because its level set at `1` recovers that subset.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 4.
-/

public section

open MeasureTheory Set Cardinal
open scoped Cardinal

namespace BoxIntegral

/-- The Cantor subtype has a nonmeasurable subset. -/
private theorem exists_nonmeasurableSet_cantorSet : ∃ A : Set cantorSet, ¬ MeasurableSet A := by
  -- The Cantor subtype is countably generated and has continuum many points via its binary coding.
  have hcard : 𝔠 ≤ #(cantorSet) := by
    have hEq : #(cantorSet) = 𝔠 := by
      calc
        #(cantorSet) = #(ℕ → Bool) := cantorSetEquivNatToBool.cardinal_eq
        _ = 𝔠 := by
          rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    simp [hEq]
  exact MeasurableSpace.exists_notMeasurableSet_of_countablyGenerated cantorSet hcard

/-- The indicator of a set is continuous away from the closure of that
set. -/
private lemma continuousAt_indicator_one_of_notMem_closure {T : Set ℝ} {x : ℝ}
    (hx : x ∉ closure T) :
    ContinuousAt (T.indicator (fun _ ↦ (1 : ℝ))) x := by
  -- Outside the closure, the indicator is locally constant with value `0`.
  have hopen : IsOpen (closure T)ᶜ := isClosed_closure.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hεpos, hball⟩
  have hEventually :
      (T.indicator (fun _ ↦ (1 : ℝ))) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x hεpos] with y hy
    have hyClosure : y ∉ closure T := hball hy
    have hyT : y ∉ T := fun hyT => hyClosure (subset_closure hyT)
    simp [Set.indicator_of_notMem, hyT]
  simpa using continuousAt_const.congr hEventually.symm

/-- If the closure of `T` has measure zero, then the indicator of `T`
is Riemann integrable on `[0,1]`. -/
private theorem riemannIntegrableOnUnitInterval_indicator_of_closure_null
    {T : Set ℝ} (hT : volume (closure T) = 0) :
    RiemannIntegrableOnUnitInterval (T.indicator (fun _ ↦ (1 : ℝ))) := by
  let I := Box.ofRealInterval 0 1 zero_lt_one
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ T.indicator (fun _ ↦ (1 : ℝ)) (x 0)
  -- Boundedness is immediate because the indicator takes only the values `0` and `1`.
  have hbounded : ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖g x‖ ≤ C := by
    refine ⟨1, ?_⟩
    intro x hx
    by_cases hxT : x 0 ∈ T
    · simp [g, Set.indicator_of_mem, hxT]
    · simp [g, Set.indicator_of_notMem, hxT]
  -- The only possible discontinuities occur above the closed null set `closure T`.
  have hcont :
      ∀ᵐ x ∂(volume.restrict (Box.Icc I)), ContinuousWithinAt g (Box.Icc I) x := by
    let bad : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' closure T
    have hbad_meas : MeasurableSet bad := by
      exact isClosed_closure.measurableSet.preimage (measurable_pi_apply 0)
    have hbad_zero : volume bad = 0 := by
      -- The unique-coordinate projection preserves volume.
      have hmap :
          Measure.map (fun x : Fin 1 → ℝ ↦ x 0) volume = volume :=
        (volume_preserving_funUnique (Fin 1) ℝ).map_eq
      calc
        volume bad = (Measure.map (fun x : Fin 1 → ℝ ↦ x 0) volume) (closure T) := by
          simpa [bad] using
            (Measure.map_apply (measurable_pi_apply 0) isClosed_closure.measurableSet).symm
        _ = volume (closure T) := by
          exact congrArg (fun μ : Measure ℝ => μ (closure T)) hmap
        _ = 0 := hT
    have hOutside :
        ∀ᵐ x ∂volume, x ∉ bad := by
      change badᶜ ∈ ae volume
      rw [mem_ae_iff]
      simpa [hbad_meas] using hbad_zero
    have hOutsideCont :
        ∀ᵐ x ∂volume, x ∈ Box.Icc I → ContinuousWithinAt g (Box.Icc I) x := by
      filter_upwards [hOutside] with x hxOutside hxI
      have hcoord : x 0 ∉ closure T := hxOutside
      have hcontAt : ContinuousAt g x := by
        simpa [g] using
          (ContinuousAt.comp' (f := fun z : Fin 1 → ℝ ↦ z 0)
            (g := T.indicator (fun _ ↦ (1 : ℝ))) (x := x)
            (continuousAt_indicator_one_of_notMem_closure (T := T) hcoord)
            (continuous_apply 0).continuousAt)
      exact hcontAt.continuousWithinAt
    exact (ae_restrict_iff' I.measurableSet_Icc).2 hOutsideCont
  -- Apply the box-integrability criterion to the lifted one-dimensional box model.
  exact BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
    (l := IntegrationParams.Riemann) hbounded volume hcont

/-- Nonmeasurability on the Cantor subtype remains nonmeasurability
after inserting the set into the unit interval subtype. -/
private theorem cantorImage_not_measurableInUnitInterval
    {A : Set cantorSet} (hA : ¬ MeasurableSet A) :
    ¬ MeasurableSet
      ((fun x : cantorSet ↦
          (⟨x.1, cantorSet_subset_unitInterval x.2⟩ : (Set.Icc (0 : ℝ) 1))) '' A) := by
  intro hImage
  let i : cantorSet → (Set.Icc (0 : ℝ) 1) := fun x ↦ ⟨x.1, cantorSet_subset_unitInterval x.2⟩
  have hi : Measurable i := by
    fun_prop
  -- Pulling back a measurable image along the canonical inclusion recovers the original set.
  have hpre :
      i ⁻¹' (i '' A) = A := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hyx : y = x := by
        apply Subtype.ext
        simpa [i] using congrArg Subtype.val hxy
      simpa [hyx] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hA_meas : MeasurableSet A := by
    have hpre_meas : MeasurableSet (i ⁻¹' (i '' A)) := hi hImage
    rw [hpre] at hpre_meas
    exact hpre_meas
  exact hA hA_meas

/-- There exists a function on `[0,1]` that is Riemann integrable but whose restriction to the
interval subtype is not Borel measurable. -/
theorem exists_riemannIntegrableOnUnitInterval_not_borelMeasurable :
    ∃ f : ℝ → ℝ,
      RiemannIntegrableOnUnitInterval f ∧
      ¬ Measurable (f ∘ Subtype.val : (Set.Icc (0 : ℝ) 1) → ℝ) := by
  classical
  obtain ⟨A, hA⟩ := exists_nonmeasurableSet_cantorSet
  let i : cantorSet → (Set.Icc (0 : ℝ) 1) := fun x ↦ ⟨x.1, cantorSet_subset_unitInterval x.2⟩
  let B : Set (Set.Icc (0 : ℝ) 1) := i '' A
  let T : Set ℝ := Subtype.val '' A
  let f : ℝ → ℝ := T.indicator (fun _ ↦ (1 : ℝ))
  have hB_not_meas : ¬ MeasurableSet B := by
    simpa [B, i] using cantorImage_not_measurableInUnitInterval hA
  have hT_subset : T ⊆ cantorSet := by
    rintro x ⟨y, hy, rfl⟩
    exact y.2
  have hclosure_subset : closure T ⊆ cantorSet := by
    exact isClosed_cantorSet.closure_subset_iff.2 hT_subset
  have hclosure_zero : volume (closure T) = 0 := by
    exact measure_mono_null hclosure_subset Real.volume_cantorSet
  refine ⟨f, riemannIntegrableOnUnitInterval_indicator_of_closure_null hclosure_zero, ?_⟩
  intro hf_meas
  -- The `{1}`-level set of the restricted indicator recovers the transported Cantor subset.
  have hB_level :
      (f ∘ Subtype.val : (Set.Icc (0 : ℝ) 1) → ℝ) ⁻¹' ({1} : Set ℝ) = B := by
    ext x
    constructor
    · intro hx
      have hxT : x.1 ∈ T := by
        by_contra hxT
        simp [f, Set.indicator_of_notMem, hxT] at hx
      rcases hxT with ⟨y, hy, hyx⟩
      exact ⟨y, hy, Subtype.ext hyx⟩
    · rintro ⟨y, hy, rfl⟩
      have hyT : y.1 ∈ T := ⟨y, hy, rfl⟩
      simp [i, f, hyT]
  have hB_meas : MeasurableSet B := by
    simpa [hB_level] using hf_meas (MeasurableSet.singleton (1 : ℝ))
  exact hB_not_meas hB_meas

end BoxIntegral
