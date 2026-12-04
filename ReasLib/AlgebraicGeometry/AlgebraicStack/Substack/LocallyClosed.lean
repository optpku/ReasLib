/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology

/-!
# Substack factorization and the topology on points

This module reexports substacks and the criterion that a morphism lands in a
substack specified by an object property when every image object satisfies
that property. It also reexports the canonical topology on the points of an
algebraic stack, in which openness can be tested by pulling back along a
smooth surjective scheme atlas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Substack.LocallyClosed

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack.Substack.LocallyClosed
