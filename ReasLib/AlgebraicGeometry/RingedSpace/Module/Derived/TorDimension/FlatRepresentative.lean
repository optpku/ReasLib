/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Flat representatives on ringed spaces

This file specializes the generic flat-representative object property to modules on a ringed
space and relates it to the canonical derived tensor product.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
