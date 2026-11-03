/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Affine
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline

@[expose] public section

universe u

/- Lemma 60.18.1: in Situation 60.7.5, a locally quasi-coherent module sheaf on
the small crystalline site has vanishing positive-degree cohomology over every
object whose thickening or source is affine. -/

