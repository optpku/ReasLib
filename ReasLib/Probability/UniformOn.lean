/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Uniform measures on finite spaces

On a finite measurable space with measurable singletons, the uniform measure
assigns a set its cardinality divided by the cardinality of the space.
In a finite additive group, right translations preserve this measure because
they permute the group and hence preserve the cardinality of preimages.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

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
