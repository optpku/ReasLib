/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Jacobson
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Irreducible
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.JacobsonSpace
public import stacks_project.Chap100.Lemma_100_7_1_SmoothLocal
public import stacks_project.Chap101.Definition_101_13_2_Closed

/-!
# Jacobson and irreducible algebraic stacks

An algebraic stack is Jacobson when it admits a surjective smooth atlas from a
Jacobson scheme. It is irreducible when every canonical topology on its points
is an irreducible space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
