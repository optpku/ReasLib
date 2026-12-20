/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The zero-truncated simplex category

The zero-truncated simplex category has one simplex up to a canonical isomorphism.  This file
keeps that fact concrete: both directions are the explicit constant monotone maps, so downstream
functor-category constructions do not depend on an opaque equality transport or a chosen witness.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial SimplexCategory.Truncated

namespace SimplexCategory.Truncated

/-- The canonical morphism from the zero simplex to an object of the zero-truncated simplex
category. -/
@[stacks 0182 "map from the zero simplex in the zero-truncated simplex category"]
def fromZero (Delta : SimplexCategory.Truncated 0) :
    (⦋0⦌₀ : SimplexCategory.Truncated 0) ⟶ Delta :=
  ObjectProperty.homMk (SimplexCategory.const ⦋0⦌ Delta.obj 0)

/-- The canonical morphism from an object of the zero-truncated simplex category to the zero
simplex. -/
@[stacks 0182 "map to the zero simplex in the zero-truncated simplex category"]
def toZero (Delta : SimplexCategory.Truncated 0) :
    Delta ⟶ (⦋0⦌₀ : SimplexCategory.Truncated 0) :=
  ObjectProperty.homMk (SimplexCategory.const Delta.obj ⦋0⦌ 0)

end SimplexCategory.Truncated
