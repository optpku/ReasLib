/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/
module

public import ReasLib.Probability.MassPartition
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public section

open MeasureTheory

namespace ProbabilityTheory

universe u

/-- The parameter is positive and the probability law on mass partitions is realized by
normalizing ranked jumps on some probability space with sample space in universe `u`. -/
@[expose] def IsNormalizedRankedJumpLaw
    (θ : ℝ) (μ : ProbabilityMeasure MassPartition) : Prop :=
  0 < θ ∧
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
      (M : Ω → RankedJumpSequence),
        HasLaw (fun ω ↦ (M ω).normalize) μ P

/-- A law realized by normalized ranked jumps at parameter `θ` has positive parameter. -/
theorem IsNormalizedRankedJumpLaw.theta_pos
    {θ : ℝ} {μ : ProbabilityMeasure MassPartition}
    (hμ : IsNormalizedRankedJumpLaw.{u} θ μ) :
    0 < θ :=
  hμ.1

end ProbabilityTheory
