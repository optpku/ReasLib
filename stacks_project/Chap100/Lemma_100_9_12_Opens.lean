/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Sets.Opens
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import stacks_project.Chap100.Lemma_100_4_7_Topology
public import stacks_project.Chap100.Lemma_100_9_10_Substack
public import stacks_project.Chap100.Lemma_100_9_11_Substack

/-!
# Opens of points of an algebraic stack

An open substack `U ⊂ X` determines the subset `|U| ⊆ |X|` as the image of
`Points.map U.ι`. This image is open in the canonical topology of Lemma 100.4.7,
and every open of `|X|` arises uniquely up to equality of `objectProperty` from
an open substack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.OpenSubstack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack.OpenSubstack
