/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Map
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.16.6: for composable scheme morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, a point
`x : X`, and a bijective residue-field map `κ(f x) ⟶ κ(x)`, the induced tangent map is
pointwise dual to the induced map on relative Kähler differentials. -/

