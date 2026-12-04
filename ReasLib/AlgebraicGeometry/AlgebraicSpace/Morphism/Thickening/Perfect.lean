/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FiniteOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback

/-!
# Finite-order thickenings and relatively perfect complexes

This module re-exports the pullback-square API and the library on finite-order thickenings,
which are closed immersions defined by nilpotent ideal sheaves. It also re-exports the
library on derived pullback of modules and relative perfectness, the condition of
pseudo-coherence together with locally finite Tor dimension over the inverse-image
structure sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsFiniteOrderThickening

end AlgebraicGeometry.AlgebraicSpace.IsFiniteOrderThickening
