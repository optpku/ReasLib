/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Morphism
public import stacks_project.Chap103.Definition_103_14_1_Sites
public import stacks_project.Chap103.«103_15_1_1_Smooth»

/-! # Restricted lisse-étale and flat-fppf site functors -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

open AlgebraicGeometry.AlgebraicStack

