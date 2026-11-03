/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.McQuillan
public import stacks_project.Chap88.Definition_88_21_1_Formal

/-!
# McQuillan affine formal algebraic spaces, functor of points

The McQuillan predicate and its directed affine thickening characterization
are provided by the shared formal algebraic space API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

