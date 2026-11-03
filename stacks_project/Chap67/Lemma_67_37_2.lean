/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Composition
import StacksCheckRecall

/-!
# Composition of smooth morphisms of algebraic spaces

The composition of a pair of smooth morphisms of algebraic spaces is
smooth.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

/- Lemma 67.37.2: The composition of smooth morphisms is smooth. -/

