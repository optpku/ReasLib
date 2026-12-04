/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# Limits and colimits of schemes

This module re-exports Mathlib's constructions of limits and colimits of
schemes. These include finite limits, the empty scheme as the initial object,
and disjoint unions as coproducts.
-/

@[expose] public section

open TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [QuasiSeparatedSpace X.carrier]
variable {n : ℕ}

end AlgebraicGeometry.Scheme
