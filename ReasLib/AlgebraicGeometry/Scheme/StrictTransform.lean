/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport

/-!
# Strict transforms

This file constructs the strict transform of a module sheaf relative to a morphism and an ideal
sheaf on the target of that morphism. The module strict transform is the quotient by sections
supported on the pulled-back closed subset, and the scheme strict transform is cut out by the
corresponding ideal sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {S S' X : Scheme.{u}}
variable (b : S' ⟶ S)

/-- The fiber-product ambient scheme for a strict-transform construction. -/
abbrev strictTransformAmbient (f : X ⟶ S) : Scheme.{u} :=
  pullback f b

/-- The closed subset obtained by pulling an ideal-sheaf support back to the strict-transform
ambient scheme along its second projection. -/
abbrev strictTransformPullbackSupport
    (E : S'.IdealSheafData) (f : X ⟶ S) :
    Closeds (strictTransformAmbient b f) :=
  (E.comap (pullback.snd f b)).support

/-- The structure sheaf on the ambient fiber product of a strict-transform construction. -/
private abbrev strictTransformRingSheaf (f : X ⟶ S) :
    TopCat.Sheaf RingCat.{u} (strictTransformAmbient b f) :=
  (strictTransformAmbient b f).ringCatSheaf

/-- The category of module sheaves on the ambient fiber product of a strict-transform
construction. -/
private abbrev strictTransformModuleCat (f : X ⟶ S) :=
  (strictTransformAmbient b f).Modules

/-- Pullback of module sheaves to the ambient fiber product of a strict-transform construction. -/
abbrev strictTransformPullbackFunctor (f : X ⟶ S) :
    X.Modules ⥤ (strictTransformAmbient b f).Modules :=
  RingedSpace.Hom.pullback (pullback.fst f b).toShHom

/-- Pullback followed by the functor of sections supported on the pulled-back closed subset. -/
noncomputable def strictTransformSupportedSectionsFunctor
    (E : S'.IdealSheafData) (f : X ⟶ S) :
    X.Modules ⥤ (strictTransformAmbient b f).Modules :=
  strictTransformPullbackFunctor b f ⋙
    SheafOfModules.ClosedSubset.SectionsWithSupport.ambientFunctor
      (strictTransformAmbient b f).ringCatSheaf (strictTransformPullbackSupport b E f)

/-- The natural inclusion of supported sections into the pulled-back module sheaf. -/
noncomputable def strictTransformSupportedSectionsInclusion
    (E : S'.IdealSheafData) (f : X ⟶ S) :
    strictTransformSupportedSectionsFunctor b E f ⟶
      strictTransformPullbackFunctor b f :=
  Functor.whiskerLeft (strictTransformPullbackFunctor b f)
      (SheafOfModules.ClosedSubset.SectionsWithSupport.ambientInclusion
        (strictTransformAmbient b f).ringCatSheaf (strictTransformPullbackSupport b E f)) ≫
    (Functor.rightUnitor (strictTransformPullbackFunctor b f)).hom

/-- The strict-transform functor is the functor-category cokernel of the natural inclusion of
supported sections into pullback. -/
noncomputable def strictTransformFunctor
    (E : S'.IdealSheafData) (f : X ⟶ S) :
    X.Modules ⥤ (strictTransformAmbient b f).Modules :=
  cokernel (strictTransformSupportedSectionsInclusion b E f)

/-- The strict transform of a module sheaf is its pullback modulo the sections supported on the
pulled-back closed subset. -/
noncomputable abbrev strictTransformModule
    (E : S'.IdealSheafData) (f : X ⟶ S) (ℱ : X.Modules) :
    (strictTransformAmbient b f).Modules :=
  (strictTransformFunctor b E f).obj ℱ

/-- The canonical natural quotient map from pullback to the strict-transform functor. -/
noncomputable def strictTransformπNat
    (E : S'.IdealSheafData) (f : X ⟶ S) :
    strictTransformPullbackFunctor b f ⟶ strictTransformFunctor b E f :=
  cokernel.π (strictTransformSupportedSectionsInclusion b E f)

/-- The canonical quotient map from the pullback of a module sheaf to its strict transform. -/
noncomputable abbrev strictTransformπ
    (E : S'.IdealSheafData) (f : X ⟶ S) (ℱ : X.Modules) :
    (strictTransformPullbackFunctor b f).obj ℱ ⟶ strictTransformModule b E f ℱ :=
  (strictTransformπNat b E f).app ℱ

end

end AlgebraicGeometry
