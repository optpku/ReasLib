/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# First exterior powers of module presheaves

The sectionwise maps from a module to its first exterior power assemble into a natural
transformation of dependent module presheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorPower

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.ExteriorPower

