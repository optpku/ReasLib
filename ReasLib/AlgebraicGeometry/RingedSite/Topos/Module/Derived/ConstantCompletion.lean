/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ConstantCoefficients
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Completion
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ConstantCompletion
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completion
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CompletionMap

/-!
# Derived-complete pushforward and pullback for constant coefficients

The restriction of `Rf_*` to `D_comp(D, Λ)` and its left adjoint `Lf_comp^*`, obtained by
derived pullback followed by the canonical derived-completion reflector.
-/

@[expose] public section

open CategoryTheory
open ObjectProperty.FullSubcategory
open RingedSite
open RingedSite.Hom
open RingedSite.Hom.ModuleDerived
open RingedSite.Hom.ModuleDerived.ConstantCompletion
open RingedSite.ToposHom
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace RingedSite.ToposHom.DerivedComplete

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [JC.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [JD.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [JC.HasSheafCompose (forget RingCat.{u})]
variable [JD.HasSheafCompose (forget RingCat.{u})]
variable [HasWeakSheafify JC AddCommGrpCat.{u}]
variable [HasWeakSheafify JD AddCommGrpCat.{u}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify JC CommRingCat.{u}]
variable [HasWeakSheafify JD CommRingCat.{u}]
variable [JC.WEqualsLocallyBijective CommRingCat.{u}]
variable [JD.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify JC RingCat.{u}]
variable [HasWeakSheafify JD RingCat.{u}]
variable [HasWeakSheafify JC (Type u)]
variable [HasWeakSheafify JD (Type u)]
variable [JC.PreservesSheafification (forget₂ CommRingCat.{u} RingCat.{u})]
variable [JD.PreservesSheafification (forget₂ CommRingCat.{u} RingCat.{u})]
variable [JC.PreservesSheafification (forget RingCat.{u})]
variable [JD.PreservesSheafification (forget RingCat.{u})]
variable [HasGlobalSectionsFunctor JC (Type u)]
variable [HasGlobalSectionsFunctor JD (Type u)]
variable [∀ X : C, HasWeakSheafify (JC.over X) AddCommGrpCat.{u}]
variable [∀ X : C, (JC.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [∀ X : D, HasWeakSheafify (JD.over X) AddCommGrpCat.{u}]
variable [∀ X : D, (JD.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]

variable (f : MorphismOfTopoiIn JC JD) (I : Ideal Λ)

end RingedSite.ToposHom.DerivedComplete
