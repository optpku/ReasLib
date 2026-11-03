/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of module-sheaf subobjects

This file owns the submodule of a stalk obtained as the range of a subobject inclusion.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace SheafOfModules.Subobject

variable {Z : TopCat.{u}} {𝒪 : Z.Sheaf RingCat.{u}}
variable {ℱ : SheafOfModules 𝒪}

namespace CommRing

variable {𝒪 : Z.Sheaf CommRingCat.{u}}
variable {ℱ : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)}

end CommRing

end SheafOfModules.Subobject
