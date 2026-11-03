/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Uniqueness
import StacksCheckRecall

/-!
# Residual gerbes from monomorphisms of singleton stacks

A monomorphism from a reduced, locally Noetherian singleton algebraic stack
whose image on points is a single point `x` produces the residual gerbe of
the target at `x`, and is equivalent to it over the target.
-/

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 100.11.12 (1): A monomorphism from a singleton algebraic stack with
point-image `{x}` implies existence of the residual gerbe at `x`. -/

/- Lemma 100.11.12 (2): The monomorphism from a reduced, locally Noetherian
singleton algebraic stack factors through the canonical residual gerbe by an
equivalence over the ambient stack. -/

