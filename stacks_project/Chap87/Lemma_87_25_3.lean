/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Surjective.BaseChange
import StacksCheckRecall

/-!
# Base change of surjective morphisms of formal algebraic spaces

A base change of a surjective morphism of formal algebraic spaces is again
surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

open AlgebraicGeometry.FormalAlgebraicSpace

/- Lemma 87.25.3: A base change of a surjective morphism of formal algebraic
spaces is a surjective morphism. -/

