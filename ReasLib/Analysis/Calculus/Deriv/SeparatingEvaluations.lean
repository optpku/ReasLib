/-
Source: https://github.com/openai/math
-/

/- Adapted from the periodic and tail-space jet proofs in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Detecting derivatives by continuous linear evaluations -/

@[expose] public section

open Filter MeasureTheory
open scoped Interval

namespace ReasLib

/-- A point-separating family of continuous linear functionals detects a prescribed
continuous derivative along a real curve in a Banach space. -/
theorem hasDerivAt_of_separatingEvaluations {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ev : ι → E →L[ℝ] ℝ)
    (hsep : Function.Injective fun x : E => fun i => ev i x)
    {F G : ℝ → E} (hG : Continuous G)
    (hd : ∀ t i, HasDerivAt (fun s => ev i (F s)) (ev i (G t)) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  have hrepr (s : ℝ) : F s = F 0 + ∫ r in (0 : ℝ)..s, G r := by
    apply hsep
    funext i
    change ev i (F s) = ev i (F 0 + ∫ r in (0 : ℝ)..s, G r)
    rw [map_add, ← (ev i).intervalIntegral_comp_comm (hG.intervalIntegrable 0 s)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r i)
      (((ev i).continuous.comp hG).intervalIntegrable 0 s)]
    abel
  let := secondCountableTopologyEither_of_left ℝ E
  exact ((intervalIntegral.integral_hasDerivAt_right (E := E)
    (hG.intervalIntegrable 0 t) hG.stronglyMeasurable.stronglyMeasurableAtFilter
    hG.continuousAt).const_add (F 0)).congr_of_eventuallyEq (Eventually.of_forall hrepr)

end ReasLib
