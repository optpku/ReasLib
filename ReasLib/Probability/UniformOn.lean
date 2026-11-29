module

public import Mathlib.Probability.UniformOn
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Algebra.Group.Equiv.Basic

public section

open Set MeasureTheory

namespace ProbabilityTheory

/-- On a finite measurable space with measurable singletons, the uniform distribution on the
whole space assigns a set its cardinality divided by the cardinality of the space. -/
theorem uniformOn_univ_apply_eq_encard_div {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (A : Set Ω) :
    uniformOn (Set.univ : Set Ω) A = A.encard / Fintype.card Ω := by
  rw [uniformOn_univ, Measure.count_apply (Set.toFinite A).measurableSet]

/-- Right translation by any element of a finite additive group with measurable singletons
preserves the uniform probability measure: the translation permutes the sample space and
therefore preserves the cardinality of each set under preimage. -/
theorem measurePreserving_add_right_uniformOn_univ {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G] (r : G) :
    MeasurePreserving ((· + r) : G → G) (uniformOn (Set.univ : Set G))
      (uniformOn (Set.univ : Set G)) := by
  have hm : Measurable ((· + r) : G → G) := measurable_of_countable _
  have hb : Function.Bijective ((· + r) : G → G) := (Equiv.addRight r).bijective
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, uniformOn_univ_apply_eq_encard_div,
    uniformOn_univ_apply_eq_encard_div, Set.encard_preimage_of_bijective hb]

end ProbabilityTheory
