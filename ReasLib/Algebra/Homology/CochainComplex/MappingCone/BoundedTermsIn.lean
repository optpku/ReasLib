/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise
public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.Bounded

/-!
# Mapping cones of bounded termwise complexes

The mapping cone construction only uses two pieces of structure from a termwise object property:
closure under binary coproducts and closure under isomorphisms.  Keeping that requirement generic
lets perfect, projective, free, and other bounded-complex APIs share the same theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable (P : ObjectProperty C) [P.IsClosedUnderBinaryCoproducts]
variable [P.IsClosedUnderIsomorphisms]

end CochainComplex
