/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.CategoryTheory.Subobject.Invariant

/-!
# Invariant subspaces of algebraic space groupoids

This module collects groupoid objects in algebraic spaces, the groupoid fibrations
associated to algebraic spaces, open, closed, and locally closed subspaces, and
factorization through substacks. It also exports the categorical invariance
predicates used to express when a subobject has equal pullbacks along the source
and target maps of a groupoid.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver.Groupoids

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

end AlgebraicGeometry.GroupoidAlgebraicSpace
