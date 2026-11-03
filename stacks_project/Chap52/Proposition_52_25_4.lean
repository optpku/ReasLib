/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.TripleHilbertPolynomial

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Proposition 52.25.4: The Euler characteristic of the integral twists of a coherent triple
by an invertible coherent triple is a polynomial, constant when the punctured support is empty. -/

