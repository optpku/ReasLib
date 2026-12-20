/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Basic
public import ReasLib.Probability.HasLaw
public import ReasLib.Probability.Kernel.RegularCondDistrib

/-!
# Laws and conditional laws of stochastic process paths

The sample-path map is measurable for the product σ-algebra on path space,
and its pushforward gives the process law. On a standard Borel sample space
with a finite measure, pushing the conditional expectation kernel through
the same map gives a regular conditional distribution of the path. Its
evaluation on a measurable path event agrees almost surely with the
conditional probability of that event.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u v w

namespace IsStochasticProcess

variable {I : Type u} {Ω : Type v} [mΩ : MeasurableSpace Ω]
variable {E : Type w} [MeasurableSpace E] {X : I → Ω → E}

/-- The path map `ω ↦ (t ↦ X t ω)` of a stochastic process is measurable for the product
σ-algebra on its path space. -/
theorem measurable_pathMap (hX : IsStochasticProcess X) :
    Measurable[mΩ] (fun ω t ↦ X t ω) :=
  Measurable.of_eval fun t ↦ hX.measurable t

/-- The law of a stochastic process under `P` is the pushforward of `P` along its path map
`ω ↦ (t ↦ X t ω)`. -/
theorem hasLaw_pathMap (P : Measure Ω) (hX : IsStochasticProcess X) :
    HasLaw (fun ω t ↦ X t ω) (P.map (fun ω t ↦ X t ω)) P :=
  ProbabilityTheory.hasLaw_map hX.measurable_pathMap.aemeasurable

/-- For a finite measure `P` on a standard Borel space `Ω`, mapping `condExpKernel P 𝒢`
along the path map of a stochastic process gives its regular conditional distribution given
the sub-σ-algebra `𝒢`. -/
theorem isRegularCondDistrib_pathMap [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hX : IsStochasticProcess X)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) :
    IsRegularCondDistrib P 𝒢 (fun ω t ↦ X t ω)
      ((condExpKernel (mΩ := mΩ) P 𝒢).map (fun ω t ↦ X t ω)) :=
  isRegularCondDistrib_condExpKernel_map (mΩ := mΩ) P
    (hX.measurable_pathMap (mΩ := mΩ)) h𝒢

/-- For a finite measure `P` on a standard Borel space `Ω`, the image of `condExpKernel P 𝒢`
under a stochastic process's path map assigns to each measurable path event `s` a real mass
that agrees `P`-almost everywhere with the conditional probability of the path lying in `s`
given the sub-σ-algebra `𝒢`. -/
theorem pathMap_condLaw_ae_eq [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hX : IsStochasticProcess X)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {s : Set (I → E)} (hs : MeasurableSet s) :
    (fun ω ↦ (((condExpKernel (mΩ := mΩ) P 𝒢).map (fun ω t ↦ X t ω)) ω).real s) =ᵐ[P]
      P⟦(fun ω t ↦ X t ω) ⁻¹' s | 𝒢⟧ :=
  condExpKernel_map_ae_eq_condExp (mΩ := mΩ) P (hX.measurable_pathMap (mΩ := mΩ)) h𝒢 hs

end IsStochasticProcess
