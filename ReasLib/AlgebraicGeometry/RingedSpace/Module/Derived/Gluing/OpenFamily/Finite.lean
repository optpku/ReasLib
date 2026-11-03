/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily.Overlap
import Mathlib.Tactic.CrossRefAttribute

/-!
# Open-family gluing over finite covers
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.OpenFamily.FiniteCover

variable {X : RingedSpace.{u}} {𝓑 : Set (Opens X.carrier)}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.OpenFamily.FiniteCover

end
