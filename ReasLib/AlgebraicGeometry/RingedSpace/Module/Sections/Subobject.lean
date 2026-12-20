/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic

/-!
# Sections of subobjects of module sheaves

This leaf gives the section-level image of a subobject of a module sheaf on an
arbitrary open subset of a ringed space.  Scheme-specific affine-open
specializations belong in `AlgebraicGeometry.Scheme.Module.Sections`.
-/

@[expose] public section

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X : RingedSpace.{u}}

/-- The linear map on sections over `U` induced by a subobject of an `𝒪_X`-module. -/
abbrev subobjectSectionsMap
    {ℱ : X.Modules} (𝒢 : Subobject ℱ) (U : Opens X.carrier) :
    letI : Module (sectionsRingOnOpen X U) ((𝒢 : X.Modules).val.obj (op U)) :=
      ((𝒢 : X.Modules).val.obj (op U)).isModule
    letI : Module (sectionsRingOnOpen X U) (ℱ.val.obj (op U)) :=
      (ℱ.val.obj (op U)).isModule
    ((𝒢 : X.Modules).val.obj (op U)) →ₗ[sectionsRingOnOpen X U] ℱ.val.obj (op U) :=
  (SheafOfModules.Subobject.inclusionApp 𝒢 (op U)).hom

/-- The section submodule over `U` cut out by a subobject of an `𝒪_X`-module. -/
abbrev subobjectSectionsSubmodule
    {ℱ : X.Modules} (𝒢 : Subobject ℱ) (U : Opens X.carrier) :
    letI : Module (sectionsRingOnOpen X U) (ℱ.val.obj (op U)) :=
      (ℱ.val.obj (op U)).isModule
    Submodule (sectionsRingOnOpen X U) (ℱ.val.obj (op U)) :=
  SheafOfModules.Subobject.sections 𝒢 (op U)

end AlgebraicGeometry.RingedSpace.Modules
