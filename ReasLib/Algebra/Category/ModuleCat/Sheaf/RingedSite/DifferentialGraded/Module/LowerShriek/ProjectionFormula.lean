/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.LowerShriek
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars.Tensor
public import ReasLib.CategoryTheory.Monoidal.Bimod.ProjectionFormula
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formula for lower shriek of differential graded modules

For a monoidal adjunction on complexes, lower shriek of right DG modules satisfies the relative
tensor projection formula against left DG modules.  The target uses the actual restricted DGA and
the carrier-preserving restriction of the left module; the comparison with the monoidal image
presentation is handled by the generic change-of-coefficients tensor isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule
open scoped SheafOfModules.RingedSite.LeftDifferentialGradedModule

noncomputable section

universe uC vC wC uD vD wD

namespace SheafOfModules.RingedSite.DifferentialGradedModule.LowerShriek.ProjectionFormula

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{wC} RingCat.{wC})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{wD} RingCat.{wD})]
variable [HasWeakSheafify JC AddCommGrpCat.{wC}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{wC}]
variable [HasWeakSheafify JD AddCommGrpCat.{wD}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{wD}]
variable [UnivLE.{max uC vC, wC}] [UnivLE.{max uD vD, wD}]
variable {OC : Sheaf JC CommRingCat.{wC}} {OD : Sheaf JD CommRingCat.{wD}}

variable {L : CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JC) (𝒪 := OC)) ℤ ⥤
  CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JD) (𝒪 := OD)) ℤ}
variable {R : CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JD) (𝒪 := OD)) ℤ ⥤
  CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JC) (𝒪 := OC)) ℤ}
variable (adj : L ⊣ R)

-- Local declaration justification (search instability): pin the source and target sites of the
-- restricted coefficient algebra throughout the dependent bifunctor signatures below.

-- Local declaration justification (search instability): the left module is always over the target
-- site in this projection-formula API, while restricted left modules live over the source site.

-- Local declaration justification (search instability): reuse the endpoint-pinned coefficient
-- comparison without exposing all site parameters in the tensor normalization declaration.

end SheafOfModules.RingedSite.DifferentialGradedModule.LowerShriek.ProjectionFormula

end
