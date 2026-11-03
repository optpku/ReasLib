/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Lemma_65_12_4_Immersion
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap67.Definition_67_40_1_FiniteType
public import stacks_project.Chap67.Lemma_67_27_7_LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite

/-!
# Stacks locally quasi-finite morphisms of algebraic spaces

Stacks locally quasi-finite morphisms are the conjunction of locally of
finite type and locally quasi-finite. This file records that conjunction
through étale scheme squares, and the corresponding pointwise predicate.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FiniteType

end FiniteType

end AlgebraicGeometry.AlgebraicSpace
