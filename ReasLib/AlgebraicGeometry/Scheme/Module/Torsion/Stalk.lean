/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Torsion.LocalCriterion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion.Affine

/-!
# Stalkwise detection of torsion-freeness

Torsion-freeness of quasicoherent module sheaves on integral schemes can be detected on their
stalks.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

namespace IsTorsionFree

end IsTorsionFree

end AlgebraicGeometry.Scheme.Modules
