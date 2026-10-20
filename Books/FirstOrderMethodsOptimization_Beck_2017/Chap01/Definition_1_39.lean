module

public import ReasLib.LinearAlgebra.LinearMap
public import Mathlib.Data.Real.Basic

@[expose] public section

universe u v

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
variable (f : E → V)

/- Definition 1.39: a function between real vector spaces is linear exactly when it preserves
every binary real linear combination. -/
#check (IsLinearMap.iff_map_linear_combination ℝ f :
  IsLinearMap ℝ f ↔
    ∀ (x y : E) (α β : ℝ), f (α • x + β • y) = α • f x + β • f y)

/- A linear transformation between real vector spaces is represented by the canonical type
of real linear maps `E →ₗ[ℝ] V`. -/
#check (E →ₗ[ℝ] V)

/- The source-facing predicate `IsLinearMap ℝ f` converts to the owner object `E →ₗ[ℝ] V` via
`IsLinearMap.mk'`, and every real linear map induces that predicate via `LinearMap.isLinear`. -/
#check (IsLinearMap.mk' f : IsLinearMap ℝ f → E →ₗ[ℝ] V)
#check (LinearMap.isLinear : ∀ (g : E →ₗ[ℝ] V), IsLinearMap ℝ (g : E → V))

end

end
