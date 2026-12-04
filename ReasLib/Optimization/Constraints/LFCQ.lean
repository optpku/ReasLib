module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs

public section

namespace ConstraintQualification

universe u v

variable {X : Type u} [AddCommMonoid X] [Module ℝ X] {ι : Type v}

/-- The linear function constraint qualification at `x` holds when each constraint indexed by
`active x` agrees on all of `X` with a real linear map. -/
@[expose] def LfcqAt (c : ι → X → ℝ) (active : X → Set ι) (x : X) : Prop :=
  ∀ i ∈ active x, ∃ ci : X →ₗ[ℝ] ℝ, c i = (ci : X → ℝ)

/-- The linear function constraint qualification is equivalent to the existence of a linear map
representing each active constraint function. -/
theorem lfcqAt_iff (c : ι → X → ℝ) (active : X → Set ι) (x : X) :
    LfcqAt c active x ↔ ∀ i ∈ active x, ∃ ci : X →ₗ[ℝ] ℝ, c i = (ci : X → ℝ) :=
  Iff.rfl

/-- Under the linear function constraint qualification at `x`, the constraint function at any
index in `active x` equals the underlying function of a real linear map. -/
theorem LfcqAt.constraint_eq_linearMap_of_mem
    {c : ι → X → ℝ} {active : X → Set ι} {x : X} {i : ι}
    (h : LfcqAt c active x) (hi : i ∈ active x) :
    ∃ ci : X →ₗ[ℝ] ℝ, c i = (ci : X → ℝ) :=
  h i hi

end ConstraintQualification
