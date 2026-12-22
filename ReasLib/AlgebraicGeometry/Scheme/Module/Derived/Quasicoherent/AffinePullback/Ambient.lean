/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition

/-!
# Ambient Affine Derived Pullback

This module compares derived extension of scalars with derived pullback of module sheaves on
affine schemes, after including complexes with quasicoherent cohomology into the ambient derived
category.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The affine equivalence from modules to quasi-coherent modules in the ringed-space
presentation. -/
noncomputable abbrev affineModuleEquivalence (A : CommRingCat.{u}) :
    ModuleCat A ≌ RingedSpace.QCoh (Spec A).toRingedSpace :=
  AlgebraicGeometry.tildeEquiv.trans (Scheme.QCoh.ringedSpaceEquivalence (Spec A))

/-- Scheme-module pullback agrees with ringed-space module pullback under the
identity-on-data presentation equivalences. -/
noncomputable def modulePullbackToRingedSpaceIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.toRingedSpace Y ≅
      Scheme.Modules.toRingedSpace X ⋙ RingedSpace.Hom.pullback f.toLRSHom.toShHom :=
  Iso.refl _

end AlgebraicGeometry.Scheme.DerivedQCoh
