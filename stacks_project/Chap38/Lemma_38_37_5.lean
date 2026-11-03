/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AlmostBlowup.CommonRefinement
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 38.37.5: two almost blowup squares with the same finite-type quasi-coherent center
over a quasi-compact quasi-separated scheme admit a common almost-blowup refinement by closed
immersions over the base; each exceptional ideal sheaf is obtained by inverse image. -/

