/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Cosimplicial
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Change of rings for modules over cosimplicial algebras

This file constructs degreewise scalar extension for modules over cosimplicial
commutative algebras and its restriction to cartesian modules.
-/

@[expose] public section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

noncomputable section

universe u

namespace CosimplicialAlgebra

variable {R : Type u} [CommRing R]
variable {A B : CosimplicialObject (CommAlgCat.{u} R)}

/-- The morphism of underlying commutative-ring presheaves induced by a morphism of
cosimplicial commutative algebras. -/
def underlyingMap (f : A ⟶ B) : commRingPresheaf A ⟶ commRingPresheaf B :=
  Functor.whiskerLeft (unopUnop SimplexCategory)
    (Functor.whiskerRight f (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}))

/-- Naturality of the underlying ring map, written as an equality of ring homomorphisms. -/
theorem underlyingMap_naturality (f : A ⟶ B) {X Y : (SimplexCategoryᵒᵖ)ᵒᵖ}
    (g : X ⟶ Y) :
    ((underlyingMap f).app Y).hom.comp ((commRingPresheaf A).map g).hom =
      ((commRingPresheaf B).map g).hom.comp ((underlyingMap f).app X).hom :=
  congrArg CommRingCat.Hom.hom ((underlyingMap f).naturality g)

namespace Module

/-- The structure map on the degreewise scalar extension of a module over a cosimplicial
algebra. -/
noncomputable def extensionStructureMap (f : A ⟶ B) (M : Module A)
    {X Y : (SimplexCategoryᵒᵖ)ᵒᵖ} (g : X ⟶ Y) :
    (ModuleCat.extendScalars ((underlyingMap f).app X).hom).obj (M.obj X) ⟶
      (ModuleCat.restrictScalars ((commRingPresheaf B).map g).hom).obj
        ((ModuleCat.extendScalars ((underlyingMap f).app Y).hom).obj (M.obj Y)) :=
  let extendedTarget :=
    (ModuleCat.extendScalars ((underlyingMap f).app Y).hom).obj (M.obj Y)
  let target :=
    (ModuleCat.restrictScalars ((commRingPresheaf B).map g).hom).obj extendedTarget
  let generator : M.obj X ⟶
      (ModuleCat.restrictScalars ((underlyingMap f).app X).hom).obj target :=
    M.map g ≫
      (ModuleCat.restrictScalars ((commRingPresheaf A).map g).hom).map
        ((ModuleCat.extendRestrictScalarsAdj
          ((underlyingMap f).app Y).hom).unit.app (M.obj Y)) ≫
      (ModuleCat.restrictScalarsComp'App
        ((commRingPresheaf A).map g).hom ((underlyingMap f).app Y).hom
        (((underlyingMap f).app Y).hom.comp ((commRingPresheaf A).map g).hom)
        rfl extendedTarget).inv ≫
      (eqToIso (congrArg
        (fun h : (commRingPresheaf A).obj X →+* (commRingPresheaf B).obj Y ↦
          (ModuleCat.restrictScalars h).obj extendedTarget)
        (underlyingMap_naturality f g))).hom ≫
      (ModuleCat.restrictScalarsComp'App
        ((underlyingMap f).app X).hom ((commRingPresheaf B).map g).hom
        (((commRingPresheaf B).map g).hom.comp ((underlyingMap f).app X).hom)
        rfl extendedTarget).hom
  ((ModuleCat.extendRestrictScalarsAdj ((underlyingMap f).app X).hom).homEquiv _ _).symm
    generator

/-- The comparison after scalar extension, via composition of scalar extensions and
the original module's base-change map. -/
noncomputable def extensionBaseChangeHom (f : A ⟶ B) (M : Module A)
    {X Y : (SimplexCategoryᵒᵖ)ᵒᵖ} (g : X ⟶ Y) :
    (ModuleCat.extendScalars ((commRingPresheaf B).map g).hom).obj
        ((ModuleCat.extendScalars ((underlyingMap f).app X).hom).obj (M.obj X)) ⟶
      (ModuleCat.extendScalars ((underlyingMap f).app Y).hom).obj (M.obj Y) :=
  (ModuleCat.extendScalarsComp ((underlyingMap f).app X).hom
    ((commRingPresheaf B).map g).hom).inv.app (M.obj X) ≫
  eqToHom (congrArg
    (fun h : (commRingPresheaf A).obj X →+* (commRingPresheaf B).obj Y ↦
      (ModuleCat.extendScalars h).obj (M.obj X))
    (underlyingMap_naturality f g).symm) ≫
  (ModuleCat.extendScalarsComp ((commRingPresheaf A).map g).hom
    ((underlyingMap f).app Y).hom).hom.app (M.obj X) ≫
  (ModuleCat.extendScalars ((underlyingMap f).app Y).hom).map
    (PresheafOfModules.BaseChange.map (commRingPresheaf A) M g)

/-- Reverse the scalar-extension comparison, using only the inverse supplied by `hM` and
the native scalar-extension composition isomorphisms. -/
noncomputable def extensionBaseChangeInv (f : A ⟶ B) (M : Module A)
    (hM : IsCartesian M) {X Y : (SimplexCategoryᵒᵖ)ᵒᵖ} (g : X ⟶ Y) :
    (ModuleCat.extendScalars ((underlyingMap f).app Y).hom).obj (M.obj Y) ⟶
      (ModuleCat.extendScalars ((commRingPresheaf B).map g).hom).obj
        ((ModuleCat.extendScalars ((underlyingMap f).app X).hom).obj (M.obj X)) :=
  (ModuleCat.extendScalars ((underlyingMap f).app Y).hom).map
    (@CategoryTheory.inv _ _ _ _
      (PresheafOfModules.BaseChange.map (commRingPresheaf A) M g) (hM g)) ≫
  (ModuleCat.extendScalarsComp ((commRingPresheaf A).map g).hom
    ((underlyingMap f).app Y).hom).inv.app (M.obj X) ≫
  eqToHom (congrArg
    (fun h : (commRingPresheaf A).obj X →+* (commRingPresheaf B).obj Y ↦
      (ModuleCat.extendScalars h).obj (M.obj X))
    (underlyingMap_naturality f g)) ≫
  (ModuleCat.extendScalarsComp ((underlyingMap f).app X).hom
    ((commRingPresheaf B).map g).hom).hom.app (M.obj X)

end Module

namespace CartesianModule

end CartesianModule

end CosimplicialAlgebra
