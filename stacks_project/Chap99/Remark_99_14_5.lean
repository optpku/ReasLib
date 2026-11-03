/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BaseChange
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize
public import stacks_project.Chap66.Definition_66_18_1_Site
public import stacks_project.Chap66.Lemma_66_33_1_Affine
public import stacks_project.Chap99.Situation_99_14_1
import StacksCheckRecall

/-!
# Polarized objects over an algebraic space

For an algebraic space `B` over `Spec ℤ`, the category `B-Polarized` consists of
polarized objects together with a morphism from the base scheme into `B`. It sits in a 2-fibre
product square over Polarized along schemes over `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

namespace polarizedOver

end polarizedOver

/- Remark 99.14.5: for an algebraic space `B` over `Spec ℤ`, the category `B-Polarized` of
polarized families equipped with a map from their base to `B` sits in a 2-fibre product square
over `Polarized` and schemes over `B`. -/

end AlgebraicGeometry.Polarized
