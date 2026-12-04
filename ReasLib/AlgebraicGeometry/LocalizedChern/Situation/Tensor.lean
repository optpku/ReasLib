/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Situation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Tensor

/-!
# Tensor product imports for localized Chern data

This module re-exports the setup for perfect derived modules with vanishing
or rank bounds away from a closed center, together with the derived tensor
product and perfectness interfaces for modules on ringed spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section
universe u

namespace AlgebraicGeometry.LocalizedChern.Situation

open RingedSpace.ModuleDerived

end AlgebraicGeometry.LocalizedChern.Situation
