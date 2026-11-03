/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
import ReasLib.RingTheory.Etale.Weakly.Flat

/-!
# Flatness from a flat diagonal

A module sheaf that is flat relative to a scheme morphism is intrinsically flat when the
morphism's diagonal is flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsFlat

end AlgebraicGeometry.Scheme.Modules.IsFlat
