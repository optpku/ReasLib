/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.TorIndependence.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 76.51.1: for a commutative square of algebraic spaces over a scheme `S`,
if `Y' ⟶ B'` and `Z' ⟶ X'` are flat, then after base change along `B ⟶ B'` the
fibre product `X ×_B Y` and `Z'` are Tor independent over `X' ×_{B'} Y'`. -/

