/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra

/-!
# Graded modules underlying differential graded modules

This leaf owns the tensor-morphism presentation of a graded module over the underlying graded
algebra of a differential graded algebra sheaf. It is kept distinct from the sectionwise
`GradedModuleSheaf` model until a tensor/sectionwise equivalence is available.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

-- Local declaration justification (parser conflict): this lexical alias avoids introducing a
-- public `Mod(𝒪)` notation overlapping the established graded-module `Mod(...)` scope; it carries
-- no local choice or instance.
local notation "ModO" => ringedSiteModuleCategory J 𝒪

namespace DifferentialGradedAlgebra

namespace GradedModule

namespace Hom

end Hom

end GradedModule

end DifferentialGradedAlgebra

end

end SheafOfModules.RingedSite
