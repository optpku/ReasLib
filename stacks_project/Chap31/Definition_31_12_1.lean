/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
import StacksCheckRecall

@[expose] public section

/-!
# Definition 31.12.1

@stack 0AVU

The canonical owner is `AlgebraicGeometry.Scheme.Modules.IsReflexive`, together with the dual,
reflexive-hull, and canonical-map API in
`ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive`.
-/

universe u

/- Definition 31.12.1: A coherent module sheaf on an integral locally Noetherian scheme is
reflexive when its canonical morphism to its double dual is an isomorphism. -/

