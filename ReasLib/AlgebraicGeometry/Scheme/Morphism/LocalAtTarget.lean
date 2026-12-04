/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic

/-!
# Zariski-local properties at the target

This module reexports the basic API for properties of scheme morphisms that can be
checked after restricting to an open cover of the target. It also provides the
affine-target criterion for such properties through `HasAffineProperty`.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsZariskiLocalAtTarget

end AlgebraicGeometry.IsZariskiLocalAtTarget
