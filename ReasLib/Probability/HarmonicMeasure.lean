/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Defs.Basic

/-!
# Harmonic measure from a boundary exit law

Given a starting law at an interior point and a measurable map recording
the exit position on the boundary, harmonic measure is the pushforward
of the starting law by that map. Its value on a measurable boundary set
is the probability of exiting in that set. Integrating a boundary
function against harmonic measure agrees with integrating its pullback
against the starting law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Topology

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [MeasurableSpace S] [TopologicalSpace S]

/-- The harmonic measure on `frontier G` at `x ∈ G` is the pushforward of the starting law
`P x` along the supplied measurable boundary-valued exit-position map. -/
noncomputable abbrev harmonicMeasure
    (P : S → ProbabilityMeasure Ω) (G : Set S)
    (exitValue : Ω → frontier G) (hExitMeas : Measurable exitValue)
    (x : G) : ProbabilityMeasure (frontier G) :=
  let _ := hExitMeas
  (P x).map exitValue

/-- Evaluating the harmonic measure on a measurable boundary set gives the starting law of
its preimage under the exit-position map. -/
@[simp] theorem harmonicMeasure_apply
    (P : S → ProbabilityMeasure Ω) (G : Set S)
    (exitValue : Ω → frontier G) (hExitMeas : Measurable exitValue)
    (x : G) {s : Set (frontier G)} (hs : MeasurableSet s) :
    harmonicMeasure P G exitValue hExitMeas x s = P x (exitValue ⁻¹' s) := by
  simpa only [harmonicMeasure] using
    ProbabilityMeasure.map_apply (P x) hExitMeas.aemeasurable hs

/-- The Bochner integral of an almost everywhere strongly measurable function against the
harmonic measure equals the integral of its pullback along the exit-position map against
the starting law. -/
theorem integral_harmonicMeasure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : S → ProbabilityMeasure Ω) (G : Set S)
    (exitValue : Ω → frontier G) (hExitMeas : Measurable exitValue)
    (x : G) {f : frontier G → F}
    (hf : AEStronglyMeasurable f (harmonicMeasure P G exitValue hExitMeas x)) :
    ∫ y, f y ∂(harmonicMeasure P G exitValue hExitMeas x : Measure (frontier G)) =
      ∫ ω, f (exitValue ω) ∂(P x : Measure Ω) := by
    simp only [harmonicMeasure, ProbabilityMeasure.toMeasure_map] at hf ⊢
    exact integral_map (μ := (P x : Measure Ω)) (φ := exitValue) hExitMeas.aemeasurable hf

end ProbabilityTheory
