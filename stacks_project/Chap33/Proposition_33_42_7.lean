/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.AffineOpen.DimensionOne.FiniteComponents

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Proposition 33.42.7: a finite set of points in a separated scheme whose quasi-compact opens
have finitely many irreducible components is contained in an affine open when the stalks at those
points are Noetherian of Krull dimension at most one. -/

