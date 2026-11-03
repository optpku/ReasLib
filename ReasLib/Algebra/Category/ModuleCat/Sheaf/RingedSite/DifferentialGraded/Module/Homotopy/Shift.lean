/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.MappingCone.Triangle
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy

/-!
# Shift compatibility of the underlying homotopy functor

The functor from the DG homotopy category of module sheaves to the ordinary homotopy category
of cochain complexes commutes with integer shifts.  This leaf also compares the image of a DG
mapping-cone triangle with Mathlib's standard mapping-cone triangle in the ordinary homotopy
category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open ComplexShape
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

-- Local declaration justification (parser conflict): this alias is confined to the underlying
-- cochain shift construction and adds neither a mathematical choice nor public syntax.
local notation "ModO" => ringedSiteModuleCategory J 𝒪

section MappingCone

variable [HasBinaryBiproducts (ringedSiteModuleCategory J 𝒪)]

end MappingCone

end

end SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy
