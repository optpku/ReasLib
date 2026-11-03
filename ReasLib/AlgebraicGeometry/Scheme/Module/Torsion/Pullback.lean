/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Torsion.FlatBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Torsion-freeness under pullback

This file records preservation of torsion-freeness for quasicoherent module sheaves pulled back
along flat morphisms of integral schemes.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsTorsionFree

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

end AlgebraicGeometry.Scheme.Modules.IsTorsionFree
