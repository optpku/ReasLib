/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.IdentityDenominator
public import Mathlib.CategoryTheory.Triangulated.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Biproducts of Source-Defined Derived Values

The split distinguished triangle attached to a binary biproduct turns the triangulated
two-out-of-three API into a reusable closure operation for source-defined derived values.  The
comparison morphisms of the resulting pointwise values are recorded separately, so applications
can use the source-definedness and value-level APIs independently.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits MorphismProperty Pretriangulated

end CategoryTheory
