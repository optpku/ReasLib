/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.LowerShriek.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Complex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded modules on a localized ringed site

This file specializes the reusable DG lower-shriek and projection-formula API to restriction from
a commutative ringed site to the slice over an object.  All monoidal and adjunction data are
inferred from the global localization instances; callers only provide the site, the object, and
the coefficient DGA.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule
open scoped SheafOfModules.RingedSite.LeftDifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{w}) (U : C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]

variable [(SheafOfModules.RingedSite.Localization.restriction O U :
  SheafOfModules.{w} (ringSheaf J O) ⥤
    SheafOfModules.{w} ((ringSheaf J O).over U)).IsRightAdjoint]

namespace ProjectionFormula

end ProjectionFormula

end SheafOfModules.RingedSite.DifferentialGradedModule.Localization

end
