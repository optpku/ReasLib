/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module

/-!
# Differential graded bimodule sheaves

This leaf owns differential graded bimodules between differential graded algebra sheaves on an
arbitrary ringed site, including their category and forgetful functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

namespace DifferentialGradedBimodule

/-- Scoped notation for differential graded bimodule sheaves. -/
scoped[SheafOfModules.RingedSite.DifferentialGradedBimodule] notation:max
    "Mod(" 𝒜:arg ", " 𝒝:arg ", " "d" ")" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedBimodule 𝒜 𝒝

end DifferentialGradedBimodule

open scoped SheafOfModules.RingedSite.DifferentialGradedBimodule

namespace DifferentialGradedBimodule

namespace Hom

end Hom

end DifferentialGradedBimodule

end

end SheafOfModules.RingedSite
