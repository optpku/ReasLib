/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.MorphismProperty.Representable.ChangeOfBase
public import ReasLib.CategoryTheory.MorphismProperty.Representable.ChangeOfSource
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.Polarized.SpaceOver
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.InSets.Forgetful

/-!
# Fibrewise base change of polarized algebraic-space families

A polarized family `(X ⟶ T, L)` over an algebraic space `T` over `Spec ℤ` determines a based
functor `S_T ⥤ᵇ Polarized` by sending a scheme-point of `T` to the representing scheme
`X_U ⟶ U` with the restricted line bundle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry hiding QuasiSeparated QuasiCompact LocallyOfFinitePresentation Flat
open AlgebraicGeometry.AlgebraicSpace 
open AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
open Functor.relativelyRepresentable
open scoped CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

-- Local declaration justification (search instability): RelativelyAmple depends on
-- the morphism `f : X ⟶ Y`, which does not appear in `IsQuasicoherent L`.

end AlgebraicGeometry.Polarized
