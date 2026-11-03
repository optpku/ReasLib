/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineQuadricCone.Ruling
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Weil
import Mathlib.Tactic.CrossRefAttribute

/-!
# A Weil divisor on the affine quadric cone that is not Q-Cartier

The ruling Weil divisor `[x = 0, z = 0]` on the affine quadric cone
`x * y - z * w = 0` in affine 4-space is not associated to any Cartier
divisor, nor is any positive multiple `n • D` with `1 < n`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AffineQuadricCone
open Scheme

universe u

namespace AlgebraicGeometry.AffineQuadricCone

end AlgebraicGeometry.AffineQuadricCone
