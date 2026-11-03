/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Functoriality
import StacksCheckRecall

/-!
# Functoriality of residual gerbes

A morphism of algebraic stacks sending `x` to `y` induces a 2-commutative
square between residual-gerbe inclusions at `x` and `y`, whenever those
residual gerbes exist.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

noncomputable section

universe u

/- Lemma 100.11.13: Let `f : X ⟶ Y` be a morphism of algebraic stacks. Let
`x ∈ |X|` with image `y ∈ |Y|`. If the residual gerbes `ιx : Zx ⟶ X` and
`ιy : Zy ⟶ Y` of `x` and `y` exist, then `f` induces a 2-commutative square
between the residual-gerbe inclusions. -/

