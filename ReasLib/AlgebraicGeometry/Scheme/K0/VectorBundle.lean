/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Resolution
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Grothendieck groups of vector bundles on schemes

This module defines the canonical comparison from the Grothendieck group of finite locally
free modules to the triangulated Grothendieck group of perfect derived modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The Grothendieck group of finite locally free `O_X`-modules, with relations from
ambient short exact sequences. -/
abbrev VectorBundleK0 (X : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.GrothendieckGroup
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)

namespace VectorBundleK0

end VectorBundleK0

end AlgebraicGeometry.Scheme
