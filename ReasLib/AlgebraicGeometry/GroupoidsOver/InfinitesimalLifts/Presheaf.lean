/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Lifts

/-!
# Presheaf of isomorphism classes of infinitesimal lifts

For a fibre object `x` over `Spec A` and an `S`-algebra map `A' ⟶ A`, an
affine test object `U` over `Spec A'` determines the thickening
`U ×_{Spec A'} Spec A`. The associated presheaf on `(Spec A').AffineOver`
sends `U` to isomorphism classes of lifts of the restriction of `x` along
this thickening.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- The infinitesimal thickening `U ×_{Spec A'} Spec A` of an affine scheme
`U` over `Spec A'` along `A' ⟶ A`. -/
def infinitesimalLiftThickening {A A' : CommRingCat.{u}} (fA : A' ⟶ A)
    (U : (Spec A').AffineOver) : Scheme.{u} :=
  pullback (Scheme.AffineOver.obj U).hom (Spec.map fA)

/-- `infinitesimalLiftThickening fA U` is the scheme pullback of the structure
morphism of `U` along `Spec.map fA`. -/
theorem infinitesimalLiftThickening_eq {A A' : CommRingCat.{u}} (fA : A' ⟶ A)
    (U : (Spec A').AffineOver) :
    infinitesimalLiftThickening fA U =
      pullback (Scheme.AffineOver.obj U).hom (Spec.map fA) :=
  rfl

/-- The first projection of the infinitesimal thickening, to the affine test
object `U`. -/
def infinitesimalLiftThickeningFst {A A' : CommRingCat.{u}} (fA : A' ⟶ A)
    (U : (Spec A').AffineOver) :
    infinitesimalLiftThickening fA U ⟶ (Scheme.AffineOver.toScheme (Spec A')).obj U :=
  pullback.fst (Scheme.AffineOver.obj U).hom (Spec.map fA)

/-- The first projection of the thickening is the pullback projection to `U`. -/
theorem infinitesimalLiftThickeningFst_eq {A A' : CommRingCat.{u}} (fA : A' ⟶ A)
    (U : (Spec A').AffineOver) :
    infinitesimalLiftThickeningFst fA U =
      pullback.fst (Scheme.AffineOver.obj U).hom (Spec.map fA) :=
  rfl

/-- The second projection of the infinitesimal thickening, to `Spec A`. -/
def infinitesimalLiftThickeningSnd {A A' : CommRingCat.{u}} (fA : A' ⟶ A)
    (U : (Spec A').AffineOver) :
    infinitesimalLiftThickening fA U ⟶ Spec A :=
  pullback.snd (Scheme.AffineOver.obj U).hom (Spec.map fA)

/-- The second projection of the thickening is the pullback projection to
`Spec A`. -/
theorem infinitesimalLiftThickeningSnd_eq {A A' : CommRingCat.{u}} (fA : A' ⟶ A)
    (U : (Spec A').AffineOver) :
    infinitesimalLiftThickeningSnd fA U =
      pullback.snd (Scheme.AffineOver.obj U).hom (Spec.map fA) :=
  rfl

/-- The structure morphism of the infinitesimal thickening over `S`. -/
def infinitesimalLiftThickeningToS {S : Scheme.{u}} {A A' : CommRingCat.{u}}
    (σA : Spec A ⟶ S) (fA : A' ⟶ A) (U : (Spec A').AffineOver) :
    infinitesimalLiftThickening fA U ⟶ S :=
  infinitesimalLiftThickeningSnd fA U ≫ σA

/-- The structure morphism of the thickening is the composite of the second
projection with `σA`. -/
theorem infinitesimalLiftThickeningToS_eq {S : Scheme.{u}} {A A' : CommRingCat.{u}}
    (σA : Spec A ⟶ S) (fA : A' ⟶ A) (U : (Spec A').AffineOver) :
    infinitesimalLiftThickeningToS σA fA U = infinitesimalLiftThickeningSnd fA U ≫ σA :=
  rfl

/-- The `Over S` arrow along which `x` is restricted to the thickening. -/
def infinitesimalLiftRestrictOverHom {S : Scheme.{u}} {A A' : CommRingCat.{u}}
    (σA : Spec A ⟶ S) (fA : A' ⟶ A) (U : (Spec A').AffineOver) :
    Over.mk (infinitesimalLiftThickeningToS σA fA U) ⟶ Over.mk σA :=
  Over.homMk (infinitesimalLiftThickeningSnd fA U) rfl

/-- The left component of the restriction base arrow is the second pullback
projection. -/
theorem infinitesimalLiftRestrictOverHom_left {S : Scheme.{u}} {A A' : CommRingCat.{u}}
    (σA : Spec A ⟶ S) (fA : A' ⟶ A) (U : (Spec A').AffineOver) :
    (infinitesimalLiftRestrictOverHom σA fA U).left = infinitesimalLiftThickeningSnd fA U :=
  rfl

/-- The restriction `y = x|_{U ×_{Spec A'} Spec A}` of a fibre object along the
thickening. -/
def infinitesimalLiftRestrict {S : Scheme.{u}} {X : GroupoidsOver S}
    {A A' : CommRingCat.{u}} (σA : Spec A ⟶ S) (fA : A' ⟶ A)
    (x : X.p.Fiber (Over.mk σA)) (U : (Spec A').AffineOver) :
    X.p.Fiber (Over.mk (infinitesimalLiftThickeningToS σA fA U)) :=
  Chosen.reindexObj X.p (infinitesimalLiftRestrictOverHom σA fA U) x

/-- Restriction of `x` to the thickening is reindexing along the second
projection. -/
theorem infinitesimalLiftRestrict_eq {S : Scheme.{u}} {X : GroupoidsOver S}
    {A A' : CommRingCat.{u}} (σA : Spec A ⟶ S) (fA : A' ⟶ A)
    (x : X.p.Fiber (Over.mk σA)) (U : (Spec A').AffineOver) :
    infinitesimalLiftRestrict σA fA x U =
      Chosen.reindexObj X.p (infinitesimalLiftRestrictOverHom σA fA U) x :=
  rfl

end AlgebraicGeometry.GroupoidsOver
