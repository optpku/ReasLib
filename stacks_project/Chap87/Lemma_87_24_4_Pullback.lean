/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import stacks_project.Chap87.Lemma_87_24_4_FiniteType
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType.BaseChange

/-!
# Base change of finite-type morphisms of formal algebraic spaces

Finite-type morphisms and locally-of-finite-type morphisms of formal algebraic
spaces are stable under arbitrary base change. This module records the
morphism-level pullback companions for `FiniteType` and the existing
`LocallyOfFiniteType` class.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

