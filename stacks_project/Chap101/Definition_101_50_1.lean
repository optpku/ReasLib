/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Integral
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack

open scoped Bicategory

universe u

/- Definition 101.50.1: an algebraic stack `X` is integral if it is reduced,
decent, `I_X ⟶ X` is quasi-compact, and `|X|` is irreducible. -/

