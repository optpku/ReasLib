/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.AffineSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 37.22.8: for a flat, locally finitely presented scheme morphism, being
Cohen--Macaulay at a point is equivalent to the existence and universal flatness
criteria for quasi-finite maps from neighborhoods into relative affine space of
the fiber dimension. -/

