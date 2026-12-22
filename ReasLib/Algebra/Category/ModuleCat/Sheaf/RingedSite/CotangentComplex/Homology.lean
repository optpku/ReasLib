/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
/-!
# Objectwise homology of the ring-level cotangent complex

This module owns the `B`-module presheaf `U ↦ H^i(L(B(U)/A(U)))` attached to a homomorphism
of sheaves of commutative rings, together with its associated sheaf of `B`-modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open HomologicalComplex
open Opposite
open PresheafOfModulesOfCommRing.DifferentialsConstruction
open SheafOfModules.RingedSite
open scoped Simplicial
open scoped IteratedEndofunctor

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex.Homology

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable {A B : Sheaf J CommRingCat.{u}}

/-- The free `A(X)`-algebra on sections of an `A`-algebra sheaf maps to the sections of the
free `A`-algebra sheaf. -/
def freeSectionsMap (Y : Under A) (X : Cᵒᵖ) :
    (CommRingCat.Under.FreeAlgebra.adjunction (A.obj.obj X)).toComonad.toFunctor.obj
        (Under.mk (Y.hom.hom.app X)) ⟶
      Under.mk
        (((SheafOfModules.RingedSite.CotangentComplex.freeForgetAdjunction A).toComonad.toFunctor.obj
            Y).hom.hom.app X) :=
  ((CommRingCat.Under.FreeAlgebra.adjunction (A.obj.obj X)).homEquiv
      (((Under.forget A ⋙
            sheafCompose J (CategoryTheory.forget CommRingCat.{u})).obj Y).obj.obj X)
      (Under.mk
        (((SheafOfModules.RingedSite.CotangentComplex.freeForgetAdjunction A).toComonad.toFunctor.obj
            Y).hom.hom.app X))).symm
    (((SheafOfModules.RingedSite.CotangentComplex.freeForgetAdjunction A).unit.app
        ((Under.forget A ⋙
            sheafCompose J (CategoryTheory.forget CommRingCat.{u})).obj Y)).hom.app X)

/-- The objectwise unit from ring-level Kähler differentials of a sheaf homomorphism to
the sections of the sheaf of relative differentials. -/
def differentialsEvaluationUnit {O₁ O₂ : Sheaf J CommRingCat.{u}} (ψ : O₁ ⟶ O₂)
    (X : Cᵒᵖ) :
    CommRingCat.KaehlerDifferential (ψ.hom.app X) ⟶
      (relativeDifferentials ψ).val.obj X :=
  ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Sheaf.ringSheafOfComm O₂).obj)).unit.app
    (relativeDifferentials' ψ.hom)).app X

end SheafOfModules.RingedSite.CotangentComplex.Homology

