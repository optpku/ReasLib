/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal.BaseChange
import StacksCheckRecall

/-!
# Base change of étale-local morphisms of algebraic spaces

If a scheme-morphism property that is étale local on source-and-target is stable
under base change, then so is its lift to morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

/- Remark 67.22.4: A scheme-morphism property that is étale local on
source-and-target and stable under base change induces a base-change-stable
property on morphisms of algebraic spaces. -/

