/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Cartesian.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 39.21.3: Let `S` be a scheme and `f : X ⟶ Y` a morphism of schemes over `S`.
The category of groupoid schemes cartesian over the Čech groupoid
`pullback (discrete Y) f` is equivalent to the category of descent data relative to
`X/Y`. -/

