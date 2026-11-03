/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AlmostBlowup.Existence
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 38.37.4: if `X` is quasi-compact and quasi-separated and `I` is a finite-type
quasi-coherent ideal sheaf on `X`, then the closed subscheme `I.subscheme` is the center of an
almost blowup square. -/

