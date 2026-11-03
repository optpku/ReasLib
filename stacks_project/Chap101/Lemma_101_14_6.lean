/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Lifting
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyInjective.Points
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

/- Lemma 101.14.6: A universally injective morphism of algebraic stacks lifts
an algebraically closed field-valued point in its image over the same field,
up to a 2-isomorphism. -/

