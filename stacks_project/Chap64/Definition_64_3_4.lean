/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Geometric
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open AlgebraicGeometry.SchemeOverField

universe u

/- Definition 64.3.4: the geometric Frobenius of a scheme `X` over a finite field
`k` with `q = p ^ f` elements is the morphism π_X : X ⟶ X over Spec(k) which
equals F_X^f. -/

