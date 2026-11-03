/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import stacks_project.Chap94.Lemma_94_14_3_Pullback
public import stacks_project.Chap100.Definition_100_4_2_Points
public import stacks_project.Chap100.Lemma_100_9_10_Substack

/-!
# Union of open substacks

A family of open substacks of an algebraic stack has a canonical union,
constructed as the strictly full subcategory of objects whose Yoneda
base-changes to the members are jointly surjective on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicStack.OpenSubstack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack.OpenSubstack
