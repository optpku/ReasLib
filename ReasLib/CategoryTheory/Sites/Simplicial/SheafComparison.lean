/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Simplicial.SheafSystem
public import ReasLib.CategoryTheory.Sites.Simplicial.MorphismDiagram

/-!
# Sheaves on the total site of a morphism diagram

Comparison functors between `Sh(C_total)` and the category of sheaf systems attached to
the morphisms of topoi `f_φ` of a covariant simplex diagram of sites.
-/

-- The public isomorphisms use private component maps without adding public component API.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [h_morphism : IsMorphismDiagram C J]
include h_morphism

/-- Direct images of `f_id` identify with the identity functor on `Sh(C n)` by continuous
pushforward along the identity law `C.map (𝟙 n) ≅ 𝟭`. -/
def toposMap_pushforward_id (n : SimplexCategory) :
    (toposMap.{u, v, w} C J (𝟙 n)).pushforward ≅ 𝟭 (Sheaf (J n).toGrothendieck (Type w)) :=
  Functor.sheafPushforwardContinuousId' (Cat.Hom.toNatIso (eqToIso (C.map_id n)))
    (Type w) (J n).toGrothendieck

/-- Pushforwards of `toposMap C J` carry canonical identity and composition comparison isomorphisms. -/
instance instHasPushforwardFunctoriality_toposMap :
    HasPushforwardFunctoriality (fun n ↦ (J n).toGrothendieck)
      (fun φ ↦ toposMap.{u, v, w} C J φ) where
  pushforwardIdIso n := toposMap_pushforward_id C J n
  pushforwardCompIso ψ φ := toposMap_pushforward_comp.{u, v, w} C J ψ φ

/-- Restriction of a system along a total-category morphism `(φ, g) : U ⟶ V`. -/
def ofSheafSystemPresheafMap
    (S : SheafSystem (fun n ↦ (J n).toGrothendieck) (fun φ ↦ toposMap C J φ))
    {U V : totalSite C} (η : U ⟶ V) :
    (S.obj (degree V)).obj.obj (op V.unop.fiber.unop) ⟶ (S.obj (degree U)).obj.obj (op U.unop.fiber.unop) :=
  (S.map (homToPair η).1).hom.app (op V.unop.fiber.unop) ≫
    (Functor.sheafPushforwardContinuousObjObjIso (C.map (homToPair η).1).toFunctor (Type w)
      (S.obj (degree U)) V.unop.fiber.unop).hom ≫
    (S.obj (degree U)).obj.map (homToPair η).2.op

/-- The component of a system morphism on sections over an object of `C_total`. -/
private def SheafSystem.Hom.appObj {S T : SheafSystem (fun n ↦ (J n).toGrothendieck)
    (fun φ ↦ toposMap C J φ)} (α : SheafSystem.Hom S T) (U : totalSite C) :
    (S.obj (degree U)).obj.obj (op U.unop.fiber.unop) ⟶ (T.obj (degree U)).obj.obj (op U.unop.fiber.unop) :=
  (α.app (degree U)).hom.app (op U.unop.fiber.unop)

end CategoryTheory.SimplicialSites
