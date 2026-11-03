/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- The coefficient category uses the actual structure-sheaf tensor. Its coproduct
-- totalizations are supplied by the native module-sheaf colimits.

/-!
# Tor-amplitude on ringed spaces

The generic Tor-amplitude API for the canonical tensor product on `Modules X` specializes to
derived modules and degree-zero module sheaves on a ringed space.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
