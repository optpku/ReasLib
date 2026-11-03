/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.BaseChange
public import stacks_project.Chap67.Lemma_67_28_8_FinitePresentation

/-!
# Base change of finite-presentation morphisms of algebraic spaces

Finite-presentation morphisms and locally-of-finite-presentation morphisms of
algebraic spaces are stable under arbitrary base change. This module records
the morphism-level pullback companions for the existing `FinitePresentation`
and `LocallyOfFinitePresentation` classes from Definition 67.28.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
