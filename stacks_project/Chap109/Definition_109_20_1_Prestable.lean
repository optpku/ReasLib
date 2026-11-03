/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Prestable
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap70.Lemma_70_14_4_Pullback
public import stacks_project.Chap76.Definition_76_55_1_AtWorstNodal
public import stacks_project.Chap99.Situation_99_15_1_Category

/-!
# Prestable morphisms of algebraic spaces

A family of curves is prestable when it is at-worst-nodal of relative
dimension 1 and the canonical unit `𝒪_Y ⟶ f_* 𝒪_X` remains an isomorphism
after every base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Prestability of a morphism of algebraic spaces. -/

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
