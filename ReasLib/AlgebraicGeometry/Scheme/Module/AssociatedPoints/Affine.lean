/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints

/-!
# Associated points on affine opens

This file compares associated primes of sections on an affine open with associated points of a
quasi-coherent scheme module.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.associatedPoints

variable {X : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent]

end AlgebraicGeometry.Scheme.Modules.associatedPoints
