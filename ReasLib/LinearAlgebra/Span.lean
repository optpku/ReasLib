module

public import Mathlib.LinearAlgebra.Span.Defs

open Set

universe u

variable {R : Type*} {M : Type u} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The span of a set is the infimum of all submodules containing that set. -/
public theorem Submodule.span_eq_sInf (C : Set M) :
    Submodule.span R C = sInf {S : Submodule R M | C ⊆ S} := by
  rfl
