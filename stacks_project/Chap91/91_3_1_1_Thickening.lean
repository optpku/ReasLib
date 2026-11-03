/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening

/-!
# Thickenings of ringed spaces

A morphism of ringed spaces is a thickening when the underlying map is a homeomorphism, the
structure-sheaf map is locally surjective, and the kernel ideal sheaf is locally nilpotent.
-/

open CategoryTheory

universe u

