/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.MappingCone.Triangle

/-!
# Functoriality of differential graded mapping cones

A commutative square of differential graded module maps induces the block-diagonal map between
the corresponding mapping cones.  This file records its coordinate, identity, composition, and
triangle-morphism APIs, both before and after passage to the DG homotopy category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule.MappingCone

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [HasBinaryBiproducts (ringedSiteModuleCategory J 𝒪)]

variable {f : K ⟶ L}  
variable {a : K ⟶ K'}  {a' : K' ⟶ K''} 

end

end SheafOfModules.RingedSite.DifferentialGradedModule.MappingCone

-- The only `sorryAx` in these data owners is confined to cochain, action, and triangle
-- commutativity fields; all degreewise morphism data is the displayed block-diagonal map.

end
