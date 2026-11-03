/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction

/-!
# Restriction comparison for morphisms of groupoids in algebraic spaces

A morphism `f : Hom G H` of groupoids in algebraic spaces induces a canonical
comparison from the arrow space of `G` into the restriction of `H` along `f.obj`.
The restriction predicate asserts that this comparison is an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
