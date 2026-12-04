/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Open covers and separated schemes

This module reexports the theory of affine schemes and affine opens, together with
open and affine open covers. It also reexports separated morphisms, characterized
by their diagonal being a closed immersion, and the affine-local criterion for
separatedness on the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.OpenCover

end AlgebraicGeometry.Scheme.OpenCover

end
