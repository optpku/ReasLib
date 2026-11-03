/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Atlas
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import stacks_project.Chap78.Lemma_78_15_1_Action
public import stacks_project.Chap78.«78_20_0_1_Points»

/-!
# Quotient stacks of groupoids in algebraic spaces

This module constructs the prestack `[U/_p R]` associated to a groupoid in algebraic spaces,
its selected fppf stackification `[U/R]`, and the canonical stackification comparison.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open Functor.IsFibered.InGroupoids.Stackification
open Pseudofunctor.CoGrothendieck
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
