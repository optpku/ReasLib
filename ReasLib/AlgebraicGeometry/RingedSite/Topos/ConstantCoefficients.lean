/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ConstantCompletion
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Ideal
public import ReasLib.CategoryTheory.Sites.GlobalSections.ToposMorphism

/-!
# Constant-coefficient morphisms of ringed topoi

A morphism of topoi `Sh(D) ⟶ Sh(C)` together with the constant sheaf `underline(Λ)` on both
sites determines a morphism of ringed topoi
`(Sh(D), underline(Λ)) ⟶ (Sh(C), underline(Λ))`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MorphismOfTopoiIn
open RingedSite
open RingedSite.Hom
open RingedSite.Hom.ModuleDerived
open RingedSite.Hom.ModuleDerived.ConstantCompletion
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace RingedSite.ToposHom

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

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]

end RingedSite.ToposHom
