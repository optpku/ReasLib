/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sets.Closeds
public import stacks_project.Chap100.Definition_100_4_2_Points
public import stacks_project.Chap100.Lemma_100_9_10_Substack
public import stacks_project.Chap100.Lemma_100_11_2_Reduced
public import stacks_project.Chap100.Lemma_100_11_3_LocallyNoetherian
public import stacks_project.Chap101.Definition_101_13_2_Closed

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.IrreducibleComponent

/-!
# Reduced induced irreducible components

The canonical reduced induced component construction and its point specifications
are re-exported here together with the historical substack imports.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

/- 107.5.19.1: Irreducible components carry their canonical reduced induced structure. -/

end AlgebraicGeometry.AlgebraicStack
