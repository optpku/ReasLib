module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

public section

open MeasureTheory

noncomputable section

universe u v w

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {I : Type v}
variable {E : Type w}

/-- Two stochastic processes are modifications, or versions, of each other
if for every time `t` the random variables `X t` and `Y t` agree almost surely. -/
abbrev AreModifications (μ : Measure Ω) (X Y : I → Ω → E) : Prop :=
  ∀ t : I, X t =ᵐ[μ] Y t

/-- Two stochastic processes are indistinguishable if there is a measurable
null set outside of which all time coordinates agree simultaneously. -/
@[expose]
def AreIndistinguishable (μ : Measure Ω) (X Y : I → Ω → E) : Prop :=
  ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧ ∀ t : I, {ω | X t ω ≠ Y t ω} ⊆ N

/-- Indistinguishable processes are modifications of one another. At each fixed time,
the disagreement set is contained in the common measurable null set and hence is null. -/
theorem areModifications_of_areIndistinguishable
    (μ : Measure Ω) (X Y : I → Ω → E) (hXY : AreIndistinguishable μ X Y) :
    AreModifications μ X Y := by
  rcases hXY with ⟨N, -, hN, hNsub⟩
  intro t
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (hNsub t) hN

end ProbabilityTheory
