/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Pullback of coherent formal modules

This file records the stagewise behavior, existence, and exactness properties of pullback
functors between categories of coherent formal modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A functor between categories of coherent formal modules is a pullback functor along `f` when
its stage objects, transition maps, and morphisms are obtained from `Scheme.Modules.pullback f`.
-/
structure IsCoherentFormalModulesPullbackFunctor
    {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (F : CoherentFormalModules Y J ⥤ CoherentFormalModules X (J.comap f)) : Prop where
  /-- Every stage object is the ordinary pullback of the corresponding module sheaf. -/
  obj_eq : ∀ (M : CoherentFormalModules Y J) (n : ℕ),
    (((F.obj M).obj).obj (op n)).obj =
      (Scheme.Modules.pullback f).obj (((M.obj).obj (op n)).obj)
  /-- Every internal transition map is the ordinary pullback of the corresponding transition
  map. -/
  transitionMap_eq : ∀ (M : CoherentFormalModules Y J) {i j : ℕ} (hij : i ≤ j),
    ((((F.obj M).obj).transitionMap hij).hom) =
      eqToHom (obj_eq M j) ≫
        (Scheme.Modules.pullback f).map (((M.obj).transitionMap hij).hom) ≫
        eqToHom (obj_eq M i).symm
  /-- Every stagewise component of a morphism is the ordinary pullback of the corresponding
  component. -/
  map_eq : ∀ {M N : CoherentFormalModules Y J} (g : M ⟶ N) (n : ℕ),
    ((F.map g).hom.app (op n)).hom =
      eqToHom (obj_eq M n) ≫
        (Scheme.Modules.pullback f).map ((g.hom.app (op n)).hom) ≫
        eqToHom (obj_eq N n).symm

namespace IsCoherentFormalModulesPullbackFunctor

/-- The stage object of a coherent-formal-module pullback functor is isomorphic to the ordinary
pullback of the corresponding module sheaf. -/
def objIso
    {X Y : Scheme.{u}} {f : X ⟶ Y} {J : Y.IdealSheafData}
    {F : CoherentFormalModules Y J ⥤ CoherentFormalModules X (J.comap f)}
    (hF : IsCoherentFormalModulesPullbackFunctor f J F)
    (M : CoherentFormalModules Y J) (n : ℕ) :
    (((F.obj M).obj).obj (op n)).obj ≅
      (Scheme.Modules.pullback f).obj (((M.obj).obj (op n)).obj) :=
  eqToIso (hF.obj_eq M n)

end IsCoherentFormalModulesPullbackFunctor

/-- The stage-object, transition-map, and morphism specifications of a coherent-formal-module
pullback functor. -/
theorem isCoherentFormalModulesPullbackFunctor_spec
    {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (F : CoherentFormalModules Y J ⥤ CoherentFormalModules X (J.comap f))
    (hF : IsCoherentFormalModulesPullbackFunctor f J F) :
    (∀ (M : CoherentFormalModules Y J) (n : ℕ),
      (((F.obj M).obj).obj (op n)).obj =
        (Scheme.Modules.pullback f).obj (((M.obj).obj (op n)).obj)) ∧
      (∀ (M : CoherentFormalModules Y J) {i j : ℕ} (hij : i ≤ j),
        ((((F.obj M).obj).transitionMap hij).hom) =
          eqToHom (hF.obj_eq M j) ≫
            (Scheme.Modules.pullback f).map (((M.obj).transitionMap hij).hom) ≫
            eqToHom (hF.obj_eq M i).symm) ∧
        ∀ {M N : CoherentFormalModules Y J} (g : M ⟶ N) (n : ℕ),
          ((F.map g).hom.app (op n)).hom =
            eqToHom (hF.obj_eq M n) ≫
              (Scheme.Modules.pullback f).map ((g.hom.app (op n)).hom) ≫
              eqToHom (hF.obj_eq N n).symm := by
  exact ⟨hF.obj_eq, hF.transitionMap_eq, hF.map_eq⟩

namespace CoherentFormalModules

variable {X Y : Scheme.{u}}

end CoherentFormalModules

end AlgebraicGeometry.Scheme
