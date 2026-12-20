/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MarkovSemigroup
public import ReasLib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Notation

/-!
# Realizations of Markov kernel semigroups

A realization consists of a coordinatewise measurable process and a
probability law for each starting state. Under the law started at `x`,
the time-zero marginal is the point mass at `x` and the time-`t`
marginal is the semigroup row at `x`. The conditional law a time interval
later is the row for that interval evaluated at the current state.
The module also transfers realizations from the full additive submonoid
of nonnegative reals to nonnegative real time itself.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 17 and 21.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

universe u v w

namespace ProbabilityTheory

section

variable {I : Type u} [Preorder I] [AddMonoid I]
variable {E : Type v} [MeasurableSpace E]

/-- A realization of a Markov kernel semigroup `κ` is a coordinatewise measurable process
`X` with a starting law `P x` for each state `x`. Under `P x`, the initial law is the Dirac
measure at `x`, the time-`t` marginal is `κ t x`, and the conditional transition law given
the generated history at time `s` is `κ t (X s ω)` for the state at time `t + s`. -/
class IsMarkovProcessRealization {Ω : Type w} [MeasurableSpace Ω] (κ : I → Kernel E E)
    (P : E → ProbabilityMeasure Ω) (X : I → Ω → E) : Prop where
  /-- The prescribed transition family is itself a Markov semigroup. -/
  semigroup : IsMarkovSemigroup κ
  /-- Every time slice `X t` is measurable on the ambient measurable space. -/
  measurable_process : ∀ t : I, Measurable (X t)
  /-- Under `P x`, the process starts from the deterministic state `x` at time `0`. -/
  initial_eq : ∀ x : E, (P x : Measure Ω).map (X 0) = Measure.dirac x
  /-- The one-time marginal at time `t` started from `x` is the kernel row `κ t x`. -/
  transition_eq : ∀ x : E, ∀ t : I, (P x : Measure Ω).map (X t) = κ t x
  /-- Under `P x`, conditioning `X (t + s)` on the history up to time `s` yields the transition
  law `κ t` evaluated at the present state `X s`. -/
  markov_property :
    ∀ x ⦃A : Set E⦄, MeasurableSet A → ∀ s t : I,
      (P x)⟦X (t + s) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
        fun ω ↦ ((κ t) (X s ω)).real A

/-- Under the starting law `P x` of a Markov-process realization, the process is at
`x` at time zero with probability one. -/
theorem IsMarkovProcessRealization.initial_singleton
    {Ω : Type w} [MeasurableSpace Ω] [MeasurableSingletonClass E]
    {κ : I → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : I → Ω → E}
    (h : IsMarkovProcessRealization κ P X) (x : E) :
    (P x : Measure Ω) (X 0 ⁻¹' {x}) = 1 := by
  have hInit := congrArg (fun ν : Measure E ↦ ν {x}) (h.initial_eq x)
  simpa [Measure.map_apply (h.measurable_process 0) (measurableSet_singleton x)] using hInit

/-- Under the starting law `P x` of a Markov-process realization, the time-zero
state equals `x` almost surely. -/
theorem IsMarkovProcessRealization.initialState_ae_eq_start
    {Ω : Type w} [MeasurableSpace Ω] [MeasurableSingletonClass E]
    {κ : I → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : I → Ω → E}
    (h : IsMarkovProcessRealization κ P X) (x : E) :
    ∀ᵐ ω ∂(P x : Measure Ω), X 0 ω = x := by
  have hmeas : MeasurableSet (X 0 ⁻¹' ({x} : Set E)) :=
    h.measurable_process 0 (measurableSet_singleton x)
  change X 0 ⁻¹' ({x} : Set E) ∈ ae (P x : Measure Ω)
  exact (mem_ae_iff_prob_eq_one hmeas).2 (h.initial_singleton x)

/-- The semigroup law, coordinate measurability, prescribed marginals, and conditional
transition law determine a Markov process realization. The marginal at time zero is Dirac
because the time-zero kernel is the identity. -/
theorem IsMarkovProcessRealization.of_transition_eq
    {Ω : Type w} [MeasurableSpace Ω]
    {κ : I → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : I → Ω → E}
    (hκ : IsMarkovSemigroup κ) (hmeas : ∀ t : I, Measurable (X t))
    (hmarginal : ∀ x : E, ∀ t : I, (P x : Measure Ω).map (X t) = κ t x)
    (hmarkov :
      ∀ x ⦃A : Set E⦄, MeasurableSet A → ∀ s t : I,
        (P x)⟦X (t + s) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ t (X s ω)).real A) :
    IsMarkovProcessRealization κ P X where
  semigroup := hκ
  measurable_process := hmeas
  initial_eq x := by rw [hmarginal x 0, hκ.zero_eq, Kernel.id_apply]
  transition_eq := hmarginal
  markov_property := hmarkov

end

section

variable {I : Type u} [Preorder I] [AddMonoid I]
variable {E : Type v} [MeasurableSpace E]
variable [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
variable [SecondCountableTopology E]
variable [OpensMeasurableSpace E]
variable {Ω : Type w} [MeasurableSpace Ω]
variable {κ : I → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : I → Ω → E}

/-- Each time slice of a Markov-process realization is strongly measurable when the state
space has a second-countable pseudometrizable topology with measurable opens. -/
theorem IsMarkovProcessRealization.stronglyMeasurable
    (hX : IsMarkovProcessRealization κ P X) (t : I) :
    StronglyMeasurable (X t) :=
  (hX.measurable_process t).stronglyMeasurable

end

/-- A realization indexed by the top additive submonoid of nonnegative real times gives a
realization on all nonnegative real times under the same starting laws. -/
theorem IsMarkovProcessRealization.fullTime
    {E : Type v} [MeasurableSpace E] {Ω : Type w} [MeasurableSpace Ω]
    {κ : NNReal → Kernel E E} {P : E → ProbabilityMeasure Ω}
    {X : (⊤ : AddSubmonoid NNReal) → Ω → E}
    (hX : IsMarkovProcessRealization (Kernel.restrictTime κ ⊤) P X) :
    IsMarkovProcessRealization κ P (fun t ↦ X ⟨t, AddSubmonoid.mem_top t⟩) where
  semigroup :=
    { isMarkovKernel t := hX.semigroup.isMarkovKernel ⟨t, AddSubmonoid.mem_top t⟩
      zero_eq := hX.semigroup.zero_eq
      comp_eq s t := hX.semigroup.comp_eq ⟨s, AddSubmonoid.mem_top s⟩ ⟨t, AddSubmonoid.mem_top t⟩ }
  measurable_process t := hX.measurable_process ⟨t, AddSubmonoid.mem_top t⟩
  initial_eq x := hX.initial_eq x
  transition_eq x t := hX.transition_eq x ⟨t, AddSubmonoid.mem_top t⟩
  markov_property := by
    intro x A hA s t
    rw [generatedFiltrationSpace_fullTime]
    exact hX.markov_property x hA ⟨s, AddSubmonoid.mem_top s⟩ ⟨t, AddSubmonoid.mem_top t⟩

end ProbabilityTheory
