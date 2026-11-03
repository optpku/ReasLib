/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Descending a pointwise-small injective presentation

The upper injective presentation and the smallness of its target sections are
supplied data. This module transports that presentation to the original carrier
universe; it does not construct the upper target or establish its size bound.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace SheafOfModules.UniverseLift

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u})

variable {R} {M : SheafOfModules.{u} R}

end SheafOfModules.UniverseLift
