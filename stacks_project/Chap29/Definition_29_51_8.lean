/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Definition 29.51.8: for a dominant locally finite type morphism `f : X ⟶ Y` of integral
schemes whose induced extension `R(Y) → R(X)` is finite-dimensional, the degree of `X` over
`Y` is the natural-number finrank of that induced extension. -/

/- Finiteness means finite-dimensionality for the function-field algebra induced by the
dominant morphism. -/

/- The induced degree is the finrank of the induced function-field algebra. -/

/- A finite induced function-field extension has positive degree. -/

