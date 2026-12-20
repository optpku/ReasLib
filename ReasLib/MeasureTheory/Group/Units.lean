/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! # Borel structure and inversion on units -/

public section

open MeasureTheory MulOpposite Units

variable {R : Type*}

section Monoid
variable [Monoid R] [TopologicalSpace R] [ContinuousMul R] [PolishSpace R]

/-- Units form a closed subspace of the product with the opposite monoid. -/
instance : PolishSpace Rˣ := by
  have : PolishSpace Rᵐᵒᵖ := opEquiv.symm.polishSpace_induced
  exact isClosedEmbedding_embedProduct.polishSpace

variable [MeasurableSpace R] [BorelSpace R]

/-- The Borel structure on units agrees with the pullback along coercion. -/
instance : BorelSpace Rˣ := by
  borelize Rˣ
  use (continuous_val.measurableEmbedding val_injective).comap_eq

theorem Units.measurableEmbedding_val : MeasurableEmbedding (@Units.val R _) :=
  continuous_val.measurableEmbedding val_injective

end Monoid

/-- Inversion of a unit extended by zero away from the units is measurable. -/
@[fun_prop]
theorem Ring.measurable_inverse [MonoidWithZero R] [TopologicalSpace R] [ContinuousMul R]
    [PolishSpace R] [MeasurableSpace R] [BorelSpace R] : Measurable (@Ring.inverse R _) :=
  Units.measurableEmbedding_val.measurable_extend continuous_coe_inv.measurable (by simp)

end
