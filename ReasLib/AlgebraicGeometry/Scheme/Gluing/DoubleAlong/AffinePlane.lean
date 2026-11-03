/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.AffinePlane
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace
import Mathlib.Tactic.CrossRefAttribute

/-!
# The affine plane with doubled origin

This file contains only the dimension-two bridge between the general doubled-origin affine-space
construction and the canonical punctured affine plane.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.DoubledOrigin

variable (k : Type u) [CommRing k]

end AlgebraicGeometry.DoubledOrigin
