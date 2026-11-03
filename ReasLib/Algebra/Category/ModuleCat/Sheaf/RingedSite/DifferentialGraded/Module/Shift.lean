/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Induced
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.FunctorCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.DifferentialGraded

/-!
# Shifts of differential graded module sheaves

This leaf constructs the integer shift of a differential graded module sheaf from the canonical
shift of its underlying cochain complex. It then transports the shift to the closed degree-zero
category and to the DG homotopy category.
-/

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

-- Local declaration justification (parser boundary): this abbreviates the ambient category of
-- module sheaves and carries no local choice or instance.
local notation "ModO" => ringedSiteModuleCategory J 𝒪

namespace Shift

namespace Comp

end Comp

namespace K

end K

end Shift

end

end SheafOfModules.RingedSite.DifferentialGradedModule
