/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Filtration
public import ReasLib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Defs
public import ReasLib.Probability.Kernel.MapWithInput

/-!
# The strong Markov property at stopping times

The strong Markov property describes the conditional expectation of
a bounded measurable future-path functional given the history at an
almost surely finite stopping time. The homogeneous formulation uses
a path kernel evaluated at the stopped state and can be stated
simultaneously for every starting law or separately under a fixed law.

In the time-inhomogeneous formulation the kernel depends on both the
stopped time and state. A jointly measurable restart map that realizes
the conditional expectation through an s-finite noise kernel gives
the required future-path kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17 and 26.
-/

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

universe u v w

variable {I : Type u} [Preorder I]
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]
variable {E : Type w} [mE : MeasurableSpace E]
variable [AddMonoid I]

/-- For a process `X`, a family of starting distributions `P`, and a path kernel `κ`,
the strong Markov property requires the following identity for each initial state `x`.
For every stopping time `τ : Ω → WithTop I` of the natural history filtration that is
almost surely finite under `P x`, and every bounded measurable path functional `f`,
the conditional expectation of `f` on the shifted future path `t ↦ X_{τ+t}` given
`𝓕_τ` agrees almost surely with the integral of `f` against the supplied kernel at
the stopped state `X_τ`. -/
@[expose]
def HasStrongMarkovProperty
    (P : E → ProbabilityMeasure Ω) (X : I → Ω → E) (κ : Kernel E (I → E)) : Prop :=
  ∀ (x : E) (τ : Ω → WithTop I)
    (hτ : IsStoppingTime (processFiltration X) τ),
    (∀ᵐ ω ∂(P x : Measure Ω), τ ω ≠ ⊤) →
    ∀ (f : (I → E) → ℝ),
    Measurable f →
    (∃ C : ℝ, ∀ y, |f y| ≤ C) →
    (P x : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace] =ᵐ[
      (P x : Measure Ω)] fun ω ↦ ∫ y, f y ∂ κ (stoppedValue X τ ω)

-- Proof sketch: unfold `HasStrongMarkovProperty`; this is exactly the defining conditional-
-- expectation identity for all finite stopping times and bounded measurable path functionals.
/-- Having the strong Markov property is equivalent to the explicit stopped-path conditional
expectation identity. -/
theorem hasStrongMarkovProperty_iff
    (P : E → ProbabilityMeasure Ω) (X : I → Ω → E) (κ : Kernel E (I → E)) :
    HasStrongMarkovProperty P X κ ↔
      ∀ (x : E) (τ : Ω → WithTop I)
        (hτ : IsStoppingTime (processFiltration X) τ),
        (∀ᵐ ω ∂(P x : Measure Ω), τ ω ≠ ⊤) →
        ∀ (f : (I → E) → ℝ),
        Measurable f →
        (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        (P x : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace] =ᵐ[
          (P x : Measure Ω)] fun ω ↦ ∫ y, f y ∂ κ (stoppedValue X τ ω) := by
  -- This theorem is the public expansion of the defining predicate.
  rfl

/-- The strong Markov property under a fixed probability measure `P` says that for every
stopping time `τ` of the natural filtration of `X` that is finite `P`-almost surely, the
conditional expectation of a bounded measurable functional of the future path given the
stopping-time σ-algebra agrees `P`-almost surely with its integral against the path kernel
`κ` at the stopped state. -/
@[expose]
def HasStrongMarkovPropertyAtStart
    (P : ProbabilityMeasure Ω) (X : I → Ω → E) (κ : Kernel E (I → E)) : Prop :=
  ∀ (τ : Ω → WithTop I)
    (hτ : IsStoppingTime (processFiltration X) τ),
    (∀ᵐ ω ∂(P : Measure Ω), τ ω ≠ ⊤) →
    ∀ (f : (I → E) → ℝ),
    Measurable f →
    (∃ C : ℝ, ∀ y, |f y| ≤ C) →
    (P : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace] =ᵐ[
      (P : Measure Ω)] fun ω ↦ ∫ y, f y ∂ κ (stoppedValue X τ ω)

/-- The strong Markov property under `P` is equivalent to the stopped-path conditional
expectation identity for all bounded measurable path functionals and all stopping times
of the natural filtration that are finite `P`-almost surely. -/
theorem hasStrongMarkovPropertyAtStart_iff
    (P : ProbabilityMeasure Ω) (X : I → Ω → E) (κ : Kernel E (I → E)) :
    HasStrongMarkovPropertyAtStart P X κ ↔
      ∀ (τ : Ω → WithTop I)
        (hτ : IsStoppingTime (processFiltration X) τ),
        (∀ᵐ ω ∂(P : Measure Ω), τ ω ≠ ⊤) →
        ∀ (f : (I → E) → ℝ),
        Measurable f →
        (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        (P : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace] =ᵐ[
          (P : Measure Ω)] fun ω ↦ ∫ y, f y ∂ κ (stoppedValue X τ ω) :=
  Iff.rfl

/-- The strong Markov property for a family `P` of starting distributions holds exactly
when the process satisfies the fixed-measure property under `P x` for every state `x`,
with the same path kernel `κ`. -/
theorem hasStrongMarkovProperty_iff_forall_atStart
    (P : E → ProbabilityMeasure Ω) (X : I → Ω → E) (κ : Kernel E (I → E)) :
    HasStrongMarkovProperty P X κ ↔ ∀ x, HasStrongMarkovPropertyAtStart (P x) X κ :=
  Iff.rfl

variable [MeasurableSpace (WithTop I)]

/-- Under a fixed law `P`, the time-inhomogeneous strong Markov property identifies the
conditional expectation of a bounded measurable future-path functional given the stopping-time
σ-algebra with its integral against the path kernel at the stopped time and state. The identity
holds `P`-almost surely for every stopping time of the natural filtration that is finite
`P`-almost surely. -/
@[expose]
def HasTimeInhomogeneousStrongMarkovPropertyAtStartNDim
    (P : ProbabilityMeasure Ω) (X : I → Ω → E)
    (κ : Kernel (WithTop I × E) (I → E)) : Prop :=
  ∀ (τ : Ω → WithTop I)
    (hτ : IsStoppingTime (processFiltration X) τ),
    (∀ᵐ ω ∂(P : Measure Ω), τ ω ≠ ⊤) →
    ∀ (f : (I → E) → ℝ),
      Measurable f →
      (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      (P : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace] =ᵐ[
        (P : Measure Ω)] fun ω ↦ ∫ y, f y ∂ κ (τ ω, stoppedValue X τ ω)

/-- Suppose that at each stopping time of the natural filtration that is finite `P`-almost
surely, the conditional expectation of each bounded measurable future-path functional is
given by integration of a jointly measurable restart map against an s-finite noise kernel.
Pairing each noise sample with the stopped time and state and applying the restart map
then gives a path kernel witnessing the time-inhomogeneous strong Markov property under `P`. -/
theorem existsStrongMarkovKernelAtStart_of_measurableRestart
    {β : Type*} [MeasurableSpace β]
    (noiseKernel : Kernel (WithTop I × E) β)
    [IsSFiniteKernel noiseKernel]
    (restartRaw : ((WithTop I × E) × β) → (I → E))
    (hRestartRaw : Measurable restartRaw)
    {Ω : Type v} [MeasurableSpace Ω]
    {X : I → Ω → E}
    {P : ProbabilityMeasure Ω}
    (hRestart :
      ∀ (τ : Ω → WithTop I)
        (hτ : IsStoppingTime (processFiltration X) τ),
        (∀ᵐ ω ∂(P : Measure Ω), τ ω ≠ ⊤) →
        ∀ (f : (I → E) → ℝ),
          Measurable f →
          (∃ C : ℝ, ∀ y, |f y| ≤ C) →
          ((P : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) |
            hτ.measurableSpace]) =ᵐ[(P : Measure Ω)] fun ω ↦
              ∫ z, f (restartRaw ((τ ω, stoppedValue X τ ω), z)) ∂noiseKernel
                (τ ω, stoppedValue X τ ω)) :
    ∃ κ : Kernel (WithTop I × E) (I → E),
      HasTimeInhomogeneousStrongMarkovPropertyAtStartNDim P X κ := by
  let g (x : WithTop I × E) (z : β) := restartRaw (x, z)
  have hg : Measurable (Function.uncurry g) := hRestartRaw
  have hKernel :
      Kernel.deterministic restartRaw hRestartRaw ∘ₖ (Kernel.id ×ₖ noiseKernel) =
        Kernel.mapWithInput noiseKernel g := by
    rw [Kernel.mapWithInput]
    exact Kernel.deterministic_comp_eq_map hRestartRaw (Kernel.id ×ₖ noiseKernel)
  refine ⟨Kernel.deterministic restartRaw hRestartRaw ∘ₖ (Kernel.id ×ₖ noiseKernel), ?_⟩
  rw [hKernel]
  intro τ hτ hτfinite f hf hbounded
  have hRow :
      (fun ω ↦ ∫ y, f y ∂ Kernel.mapWithInput noiseKernel g (τ ω, stoppedValue X τ ω)) =
        fun ω ↦ ∫ z, f (restartRaw ((τ ω, stoppedValue X τ ω), z)) ∂
          noiseKernel (τ ω, stoppedValue X τ ω) := by
    funext ω
    exact Kernel.integral_mapWithInput noiseKernel hg (τ ω, stoppedValue X τ ω) hf
  rw [hRow]
  exact hRestart τ hτ hτfinite f hf hbounded

end ProbabilityTheory
