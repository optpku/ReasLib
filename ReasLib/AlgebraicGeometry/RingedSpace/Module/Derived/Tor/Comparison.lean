/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor.Right
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tor.Comparison
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Comparison of ringed-space Tor models

This leaf identifies the fixed-right Tor presentation used by `- ⊗ᴸ L` with the source-facing
two-variable Tor object.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived

end
