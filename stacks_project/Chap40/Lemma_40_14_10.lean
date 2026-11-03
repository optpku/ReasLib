/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineOpen.DimensionOne
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 40.14.10: if the source and target maps of a groupoid scheme are finite, its
object scheme is separated and locally Noetherian, and every point in the orbit of `u` has
stalk dimension at most one, then `u` has an invariant affine open neighbourhood. -/

