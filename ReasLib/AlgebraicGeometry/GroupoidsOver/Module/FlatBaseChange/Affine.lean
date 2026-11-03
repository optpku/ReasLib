/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Affine
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.SmallSections
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Pushforward
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Affine direct images of modules with flat base change -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.LQCohFbc

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) 

end AlgebraicGeometry.GroupoidsOver.LQCohFbc
