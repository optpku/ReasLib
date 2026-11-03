/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective.Composition
import StacksCheckRecall

/-!
# Composition of universally injective morphisms of algebraic spaces

The composition of a pair of universally injective morphisms of algebraic spaces
is universally injective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

/- Lemma 67.19.7: The composition of universally injective morphisms of algebraic
spaces is universally injective. -/

