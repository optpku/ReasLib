/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

/- Definition 67.19.3: a morphism `f : X ⟶ Y` of algebraic spaces over a scheme
`S` is universally injective if for every morphism `Y' ⟶ Y` of algebraic spaces
over `S` the induced map `|Y' ×_Y X| ⟶ |Y'|` is injective. -/

