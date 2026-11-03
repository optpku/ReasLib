/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.TensorPower
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear

/-!
# Geometric multiplication and restriction of line-bundle forms

The maps below are fixed by the relative-spectrum universal map and the de Rham map
of the punctured-open immersion. They are constructed before any homogeneous pieces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)

/-- Restriction of scalars from `𝒪_X` to `f⁻¹𝒪_S`, used to compare the geometric
homogeneous `𝒪_X`-modules with the terms of the pushed-forward de Rham complexes. -/
abbrev restrictToBaseModules :
    X.Modules ⥤ Modules f.toLRSHom.toShHom :=
  SheafOfModules.RingedSite.restrictionAlong.{u, u, u, u}
    (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
