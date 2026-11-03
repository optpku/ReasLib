/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Flat
import StacksCheckRecall

/-!
# Flatness of morphisms of thickenings of algebraic stacks
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory
open AlgebraicGeometry.AlgebraicStack

universe u

/- Lemma 106.5.1: in a 2-commutative triangle of thickenings of algebraic
stacks, with Y' ⟶ B' locally of finite type, X' ⟶ B' flat and locally of finite
presentation, f flat, and both vertical squares 2-fibre products, f' is flat
and Y' ⟶ B' is flat at every point of |Y'| in the image of |f'|. -/

