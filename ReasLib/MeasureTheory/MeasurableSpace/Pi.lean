module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace MeasureTheory

universe u v

variable {I : Type u} {E : Type v}

/-- The projection of a path in `I → E` to the finite tuple of coordinates selected by `j`. -/
def finiteCoordinateProjection {n : ℕ} (j : Π _ : Finset.Iic n, I) :
    (I → E) → Π _ : Finset.Iic n, E :=
  fun ω k ↦ ω (j k)

variable [MeasurableSpace E] in
/-- The projection to a finite tuple of coordinates is measurable. -/
theorem measurable_finiteCoordinateProjection {n : ℕ} (j : Π _ : Finset.Iic n, I) :
    Measurable (finiteCoordinateProjection j : (I → E) → Π _ : Finset.Iic n, E) := by
  -- Proof comment: each finite coordinate is just evaluation on the product path space.
  refine measurable_pi_lambda _ ?_
  intro k
  exact measurable_pi_apply (j k)

end MeasureTheory
