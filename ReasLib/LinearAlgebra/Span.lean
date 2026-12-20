/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Span as an infimum

For a module over a semiring, `Submodule.span_eq_sInf` expresses the span of a set as
the infimum of all submodules containing it. This identifies the span as the least
submodule containing the set.
-/

open Set

universe u

variable {R : Type*} {M : Type u} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The span of a set is the infimum of all submodules containing that set. -/
public theorem Submodule.span_eq_sInf (C : Set M) :
    Submodule.span R C = sInf {S : Submodule R M | C ⊆ S} := by
  rfl
