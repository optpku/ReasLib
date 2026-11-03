/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.Representability
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Proposition 44.2.6: if every `d`-tuple of points in a fiber of `X ⟶ S` is
contained in an affine open of `X`, then the degree-`d` Hilbert functor is representable
by a scheme. -/

