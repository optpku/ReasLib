/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Meromorphic stalks and function fields

This module re-exports the sheaf of meromorphic functions, obtained by
sheafifying the total-quotient presheaf, and the maps from regular functions
to its stalks. It also re-exports the function field of an integral scheme,
defined by the stalk of the structure sheaf at the generic point.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

end AlgebraicGeometry.Scheme
