/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.OpenMap
public import stacks_project.Chap101.Definition_101_13_2_Closed

/-!
# Open maps on points of algebraic stacks

A morphism of algebraic stacks induces an open map on underlying point spaces
when `Points.map f` is open for every pair of canonical topologies. Competing
topologies remain explicit parameters, parallel to `isClosedMapOnPoints`.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

open AlgebraicGeometry.AlgebraicStack

