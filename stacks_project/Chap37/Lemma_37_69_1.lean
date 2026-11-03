/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence.BaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 37.69.1: for a commutative square of schemes and a base change, if
`Y' ⟶ S'` and `Z' ⟶ X'` are flat, then the base-changed product and `Z'` are Tor
independent over `X' ×[S'] Y'`. -/

