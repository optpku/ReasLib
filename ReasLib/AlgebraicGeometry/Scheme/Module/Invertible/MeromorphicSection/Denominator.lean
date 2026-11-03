/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Denominator ideals of regular meromorphic sections

A meromorphic section of an invertible module determines an ideal of local
functions whose product with the section is regular.  This module realizes
that ideal as a categorical pullback and records its geometric properties.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory Opposite TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The meromorphic extension of an `𝒪_X`-module, restricted back to an
`𝒪_X`-module. -/
noncomputable abbrev restrictedMeromorphicSectionSheaf (ℒ : X.Modules) : X.Modules :=
  (restrictionAlong X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).obj
    (X.toLocallyRingedSpace.meromorphicSectionSheaf ℒ)

namespace RegularMeromorphicSectionIdealSheaf

end RegularMeromorphicSectionIdealSheaf

end AlgebraicGeometry.Scheme
