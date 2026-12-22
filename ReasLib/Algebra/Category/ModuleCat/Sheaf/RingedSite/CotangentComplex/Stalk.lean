/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Stalk
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Stalk comparison for the sheaf cotangent complex

Canonical identification of the stalk of `L(φ)` at a site point `p` with the
algebra cotangent complex of the stalk map `A_p ⟶ B_p`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open HomologicalComplex
open Opposite
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open PresheafOfModulesOfCommRing.DifferentialsConstruction
open scoped SheafOfModules.RingedSite.CotangentComplex
open scoped Simplicial ZeroObject IteratedEndofunctor ChangeOfRings

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] [LocallySmall.{u} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

namespace Stalk

variable {A B : Sheaf J CommRingCat.{u}} (φ : A ⟶ B) (p : Point.{u} J)

private def skyscraperForgetHomApp (R : CommRingCat.{u}) (U : Cᵒᵖ) :=
  (preservesLimitIso (CategoryTheory.forget CommRingCat.{u})
    (Discrete.functor fun _ : p.fiber.obj U.unop ↦ R)).hom

private def skyscraperForgetInvApp (R : CommRingCat.{u}) (U : Cᵒᵖ) :=
  (preservesLimitIso (CategoryTheory.forget CommRingCat.{u})
    (Discrete.functor fun _ : p.fiber.obj U.unop ↦ R)).inv

-- Specify the canonical sheaf coproducts directly in the free-algebra functors.

private def derivationAddApp {X Y : Sheaf J CommRingCat.{u}} (ψ : X ⟶ Y)
    (U : Cᵒᵖ) :
    (Y.obj ⋙ forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u}).obj U ⟶
      (relativeDifferentials ψ).val.presheaf.obj U :=
  AddCommGrpCat.ofHom (relativeDifferential ψ).d

private def differentialsPresheafToSkyscraperApp {X Y : Sheaf J CommRingCat.{u}} (ψ : X ⟶ Y) (U : Cᵒᵖ) :
    ((relativeDifferentials' ψ.hom).presheaf).obj U ⟶ (p.skyscraperPresheaf
        ((forget₂ (ModuleCat.{u} (p.stalkCommRing Y)) AddCommGrpCat.{u}).obj
          (CommRingCat.KaehlerDifferential (p.stalkCommRingMap ψ)))).obj U :=
    Pi.lift (fun x ↦
      (forget₂ (ModuleCat.{u} (Y.obj.obj U)) AddCommGrpCat.{u}).map
        (CommRingCat.KaehlerDifferential.map
          (g' := p.toPresheafFiber U.unop x Y.obj)
          (p.toPresheafFiber_naturality ψ.hom U.unop x)))

private def restrictSheafModuleStalkHomFun {O₂ O₃ : Sheaf J CommRingCat.{u}} (α : O₂ ⟶ O₃)
    (M : SheafOfModules (Sheaf.ringSheafOfComm O₃)) :
    ((p.sheafModuleStalkFunctor (Sheaf.ringSheafOfComm O₂)).obj ((restrictionAlong α).obj M)) → ((ModuleCat.restrictScalars (p.presheafFiber.map (Sheaf.ringSheafOfCommMap α).hom).hom).obj
        ((p.sheafModuleStalkFunctor (Sheaf.ringSheafOfComm O₃)).obj M)) := id

private def restrictSheafModuleStalkInvFun {O₂ O₃ : Sheaf J CommRingCat.{u}} (α : O₂ ⟶ O₃)
    (M : SheafOfModules (Sheaf.ringSheafOfComm O₃)) :
    ((ModuleCat.restrictScalars (p.presheafFiber.map (Sheaf.ringSheafOfCommMap α).hom).hom).obj
        ((p.sheafModuleStalkFunctor (Sheaf.ringSheafOfComm O₃)).obj M)) → ((p.sheafModuleStalkFunctor (Sheaf.ringSheafOfComm O₂)).obj ((restrictionAlong α).obj M)) := id

private def sheafificationStalkGermApp {O : Sheaf J CommRingCat.{u}}
    (F : PresheafOfModules.{max u v} (Sheaf.ringSheafOfComm O).obj) (U : Cᵒᵖ) :
    F.presheaf.obj U ⟶
      (p.skyscraperPresheaf (A := AddCommGrpCat.{max u v})
        (p.presheafFiber.obj F.presheaf)).obj U :=
  Pi.lift (fun x ↦ p.toPresheafFiber U.unop x F.presheaf)

/-- The germ ring homomorphism from sections of a commutative ring sheaf to the stalk. -/
private def germHom {O : Sheaf J CommRingCat.{u}} (U : C) (x : p.fiber.obj U) :
    (Sheaf.ringSheafOfComm O).obj.obj (op U) →+* p.stalkCommRing O :=
  ((forget₂ CommRingCat RingCat.{u}).map (p.toPresheafFiber U x O.obj)).hom

/-- The value of the module skyscraper at one object of the site. -/
private def moduleSkyscraperObj {O : Sheaf J CommRingCat.{u}}
    (N : ModuleCat.{u} (p.stalkCommRing O)) (U : Cᵒᵖ) :
    ModuleCat ((Sheaf.ringSheafOfComm O).obj.obj U) :=
  ∏ᶜ fun x : p.fiber.obj U.unop ↦
    (ModuleCat.restrictScalars (germHom p U.unop x)).obj N

end Stalk

end SheafOfModules.RingedSite.CotangentComplex

end
end
