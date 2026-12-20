/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Map

/-!
# Marking random measures

At each sample point, the mark function assigns a mark to every point of the
base space. The marked measure is the pushforward of the base measure under
the map pairing each point with its mark. It is a measure on the product of
the base and mark spaces. The pushforward takes the value zero if the graph
map fails to be almost everywhere measurable for the base measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory

universe u v w

namespace ProbabilityTheory

variable {Ω : Type u} {E : Type v} [MeasurableSpace E] {F : Type w} [MeasurableSpace F]

/-- Mark a family of measures `X` by pushing each `X ω` forward along the graph map
`x ↦ (x, Y x ω)`. The result at `ω` is zero if the graph map is not almost everywhere
measurable with respect to `X ω`, by the convention for `Measure.map`. -/
@[expose]
noncomputable def markRandomMeasure
    (X : Ω → Measure E) (Y : E → Ω → F) : Ω → Measure (E × F) :=
  fun ω ↦ Measure.map (fun x ↦ (x, Y x ω)) (X ω)

/-- At each index `ω`, the marked measure is the pushforward of `X ω` along
`x ↦ (x, Y x ω)`. -/
theorem markRandomMeasure_apply
    (X : Ω → Measure E) (Y : E → Ω → F) (ω : Ω) :
    markRandomMeasure X Y ω = Measure.map (fun x ↦ (x, Y x ω)) (X ω) := by
  rfl

end ProbabilityTheory
