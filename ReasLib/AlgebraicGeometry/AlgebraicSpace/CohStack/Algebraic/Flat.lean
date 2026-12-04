/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Algebraic stacks of coherent sheaves and flatness

This module re-exports the algebraic stack framework, where algebraicity is expressed
by a diagonal representable by algebraic spaces and a smooth surjective scheme atlas.
It also re-exports the groupoid fibration of finitely presented modules that are flat
over the parameter scheme and have proper support, and flatness of morphisms of
algebraic spaces as tested on étale scheme squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

end AlgebraicGeometry.AlgebraicSpace.CohStack
