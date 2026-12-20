/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.Hom
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # Complete local objects and local morphisms

Objects lie over spectra of Noetherian complete local algebras with finite-type
residue field. Morphisms are arrows inducing local homomorphisms of these algebras.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing

noncomputable section

universe u v

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- An object over a Noetherian complete local algebra with finite-type residue field. -/
def CompleteLocalObject (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, v} (Over S)) :=
  Σ' base : CompleteLocalSAlgebra S,
    Σ' object : X.total, X.p.obj object = Over.mk base.toS

namespace CompleteLocalObject

variable {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, v} (Over S)}

/-- The complete local algebra underlying an object. -/
def base (x : CompleteLocalObject X) : CompleteLocalSAlgebra S := x.1

/-- The underlying object of the total category. -/
def object (x : CompleteLocalObject X) : X.total := x.2.1

/-- The underlying object lies over its complete local spectrum. -/
def over_obj (x : CompleteLocalObject X) :
    X.p.obj x.object = Over.mk x.base.toS := x.2.2

/-- Package an object over a complete local spectrum. -/
def of (base : CompleteLocalSAlgebra S) (object : X.total)
    (over_obj : X.p.obj object = Over.mk base.toS) : CompleteLocalObject X :=
  ⟨base, object, over_obj⟩

/-- A complete local object lies over its stored spectrum. -/
theorem spec (x : CompleteLocalObject X) :
    X.p.obj x.object = Over.mk x.base.toS := x.over_obj

/-- Underlying morphism of spectra induced by a morphism of complete local
objects. -/
def schemeHom {x y : CompleteLocalObject X} (f : x.object ⟶ y.object) :
    Spec (CommRingCat.of x.base.carrier) ⟶ Spec (CommRingCat.of y.base.carrier) :=
  eqToHom (congrArg Over.left x.over_obj).symm ≫ (X.p.map f).left ≫
    eqToHom (congrArg Over.left y.over_obj)

/-- Ring homomorphism associated to a morphism of complete local objects. -/
def ringHom {x y : CompleteLocalObject X} (f : x.object ⟶ y.object) :
    y.base.carrier →+* x.base.carrier :=
  CommRingCat.Hom.hom <|
    (Scheme.ΓSpecIso (CommRingCat.of y.base.carrier)).inv ≫ (schemeHom f).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of x.base.carrier)).hom

/-- Morphisms of complete local objects are arrows whose induced ring maps are local. -/
def Hom (x y : CompleteLocalObject X) :=
  {f : x.object ⟶ y.object // IsLocalHom (ringHom f)}

/-- Package an arrow with its locality condition. -/
def Hom.of {x y : CompleteLocalObject X} (f : x.object ⟶ y.object)
    (hf : IsLocalHom (ringHom f)) : Hom x y := ⟨f, hf⟩

/-- The underlying arrow of a local morphism. -/
def Hom.hom {x y : CompleteLocalObject X} (f : Hom x y) : x.object ⟶ y.object := f.1

/-- The ring map of a local morphism is local. -/
theorem ringHom_isLocalHom {x y : CompleteLocalObject X} (f : Hom x y) :
    IsLocalHom (ringHom f.hom) := f.2

/-- Underlying morphism in `Over S` induced by a morphism of complete local
objects. -/
def overHom {x y : CompleteLocalObject X} (f : x.object ⟶ y.object) :
    Over.mk x.base.toS ⟶ Over.mk y.base.toS :=
  eqToHom x.over_obj.symm ≫ X.p.map f ≫ eqToHom y.over_obj

/-- A morphism of complete local objects lies over `overHom`. -/
theorem overHom_isHomLift {x y : CompleteLocalObject X} (f : x.object ⟶ y.object) :
    X.p.IsHomLift (overHom f) f :=
  IsHomLift.of_fac X.p (overHom f) f x.over_obj y.over_obj rfl

/-- A fibre object over a complete local spectrum determines a complete local object. -/
def ofFiber (R : CompleteLocalSAlgebra S) (x : X.p.Fiber (Over.mk R.toS)) :
    CompleteLocalObject X := of R (Fiber.fiberInclusion.obj x) x.property

end CompleteLocalObject

end AlgebraicGeometry.GroupoidsOver
