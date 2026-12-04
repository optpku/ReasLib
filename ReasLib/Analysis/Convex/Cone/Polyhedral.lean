module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

/-- A convex cone is polyhedral if it can be described by finitely many linear inequalities
(an `H`-representation): there are finitely many linear functionals `φ i` such that
`x ∈ C` iff `0 ≤ φ i x` for all `i`. -/
def ConvexCone.IsPolyhedral {V : Type*} [AddCommGroup V] [Module ℝ V] (C : ConvexCone ℝ V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : ι → V →ₗ[ℝ] ℝ),
    (C : Set V) = { x | ∀ i, 0 ≤ φ i x }
