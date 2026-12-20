/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Measurability for the invariant sigma-algebra

For a self-map, its invariant sigma-algebra consists of measurable sets fixed by
taking preimages. An ambient-measurable real-valued function is measurable for
this sigma-algebra exactly when composing it with the self-map leaves it
pointwise unchanged.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

open scoped MeasureTheory

namespace MeasurableSpace

universe u

-- Measurable singleton fibers detect pointwise equality. Conversely, pointwise
-- invariance makes every measurable preimage strictly invariant.
/-- An ambient-measurable real-valued function is measurable for the invariant σ-algebra
of a self-map `τ` if and only if it is pointwise invariant under `τ`. -/
public theorem measurable_invariants_iff_comp_eq
    {Ω : Type u} [MeasurableSpace Ω] {τ : Ω → Ω} {f : Ω → ℝ}
    (hf : Measurable f) :
    Measurable[MeasurableSpace.invariants τ] f ↔ f ∘ τ = f := by
  constructor
  · exact MeasurableSpace.comp_eq_of_measurable_invariants
  · intro hcomp
    rw [MeasurableSpace.measurable_invariants_dom]
    refine ⟨hf, ?_⟩
    intro s _
    rw [hcomp]

end MeasurableSpace
