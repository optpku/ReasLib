/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Separated
import StacksCheckRecall

/-!
# Separated representable morphisms of algebraic stacks

A morphism of algebraic stacks representable by algebraic spaces is separated
in the scheme-slice sense of algebraic spaces if and only if its relative
2-diagonal is a closed immersion, equivalently proper, equivalently
universally closed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

/- Lemma 101.3.5: A morphism of algebraic stacks representable by algebraic
spaces is separated if and only if its relative 2-diagonal is a closed
immersion, equivalently proper, equivalently universally closed. -/

