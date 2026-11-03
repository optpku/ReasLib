/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra.Monoid.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of differential graded algebra sheaves

Differential graded algebra sheaves are transported through their canonical presentation as monoid
objects in cochain complexes.  This makes `Functor.mapMon` and `Adjunction.mapMon` the reusable
owners; homogeneous multiplication and unit maps are not rebuilt for each geometric functor.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe uC vC wC uD vD wD

namespace SheafOfModules.RingedSite.DifferentialGradedAlgebra

section

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{wC} RingCat.{wC})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{wD} RingCat.{wD})]
variable [HasWeakSheafify JC AddCommGrpCat.{wC}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{wC}]
variable [HasWeakSheafify JD AddCommGrpCat.{wD}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{wD}]
variable [UnivLE.{max uC vC, wC}] [UnivLE.{max uD vD, wD}]
variable {OC : Sheaf JC CommRingCat.{wC}}
variable {OD : Sheaf JD CommRingCat.{wD}}

section Map

variable (F : CochainComplex (moduleCategory (J := JC) (𝒪 := OC)) ℤ ⥤
  CochainComplex (moduleCategory (J := JD) (𝒪 := OD)) ℤ)

end Map

section Adjunction

variable (F : CochainComplex (moduleCategory (J := JC) (𝒪 := OC)) ℤ ⥤
  CochainComplex (moduleCategory (J := JD) (𝒪 := OD)) ℤ)

variable {F}
variable (G : CochainComplex (moduleCategory (J := JD) (𝒪 := OD)) ℤ ⥤
  CochainComplex (moduleCategory (J := JC) (𝒪 := OC)) ℤ)

end Adjunction

end

end SheafOfModules.RingedSite.DifferentialGradedAlgebra

end
