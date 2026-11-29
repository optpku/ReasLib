module

public import Mathlib.MeasureTheory.Measure.Map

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
