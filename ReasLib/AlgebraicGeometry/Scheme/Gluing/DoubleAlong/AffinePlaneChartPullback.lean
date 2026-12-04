/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace

/-!
# Pullback imports for charts of the affine plane with doubled origin

This module re-exports scheme pullbacks and the finite-dimensional affine-space
constructions used for doubling the origin. In dimension two these provide the
affine plane, its two coordinate functions, and the open complement of the zero
section used as the common open for gluing.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.DoubledOrigin

end AlgebraicGeometry.DoubledOrigin
