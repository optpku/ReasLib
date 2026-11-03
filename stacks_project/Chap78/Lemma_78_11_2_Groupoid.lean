/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap78.Definition_78_11_1_Groupoid
public import stacks_project.Chap78.Definition_78_4_1_PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation

/-!
# Pre-relations of groupoids in algebraic spaces

This module records the forgetful map sending a groupoid in algebraic spaces over `B`
to the pre-relation `j = (t, s) : R ⟶ U ⨯ U`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
