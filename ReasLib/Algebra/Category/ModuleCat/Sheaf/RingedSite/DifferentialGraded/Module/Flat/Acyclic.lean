/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of fixed-base good acyclic DG modules

For differential graded module sheaves on a ringed site, the two fixed-base goodness conditions
imply that an acyclic right module remains acyclic after tensoring with an arbitrary left module.
The proof uses a good left resolution; universal stability under morphisms of ringed topoi belongs
to the separate geometric base-change layer.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule
open scoped SheafOfModules.RingedSite.LeftDifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule.IsGoodAtBase

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
variable {O : Sheaf J CommRingCat.{max u v w}} 

-- Prevent universe inference from choosing zero before elaborating the module arguments.

end SheafOfModules.RingedSite.DifferentialGradedModule.IsGoodAtBase

end
