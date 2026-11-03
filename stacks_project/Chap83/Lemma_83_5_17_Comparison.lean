/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Comparison
public import stacks_project.Chap83.Definition_83_4_1_Invariant

/-!
# Comparison square of a pre-relation and a morphism

The canonical comparison morphism, its pullback projections, and the induced
kernel-pair morphism are available from their shared mathematical owner.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits
open AlgebraicGeometry.AlgebraicSpace.PreRelation

universe u

