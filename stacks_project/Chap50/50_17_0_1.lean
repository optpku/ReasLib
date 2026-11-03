/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Square
import StacksCheckRecall

open CategoryTheory

universe u

/- 50.17.0.1: the canonical blowup square with
`E = (I.comap b).subscheme`, `Z = I.subscheme`, and arrows
`j : E ⟶ X'`, `p : E ⟶ Z`, `b : X' ⟶ X`, and `i : Z ⟶ X`. -/

