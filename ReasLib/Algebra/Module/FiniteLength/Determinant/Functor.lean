/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant.Properties
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.Algebra.Module.FiniteLength.Determinant.ExteriorPower
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Functoriality

/-!
# Functoriality of finite-length determinant spaces

This file bundles the action of module isomorphisms on determinant spaces as a functor between
cores.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Module.FiniteLengthDeterminant

/-- The property of a module object that its underlying module has finite length. -/
def moduleProperty (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  _root_.Module.FiniteLengthDeterminant.Properties.moduleProperty R

/-- The property of a vector-space object that its dimension is exactly one. -/
def lineProperty (κ : Type u) [Field κ] : ObjectProperty (ModuleCat.{v} κ) :=
  _root_.Module.FiniteLengthDeterminant.Properties.lineProperty κ

/-- The groupoid of finite-length `R`-module objects and their isomorphisms. -/
abbrev ModuleCore (R : Type u) [CommRing R] :=
  Core ((moduleProperty.{u, v} R).FullSubcategory)

/-- The groupoid of one-dimensional `κ`-vector-space objects and their isomorphisms. -/
abbrev LineCore (κ : Type u) [Field κ] :=
  Core ((lineProperty.{u, v} κ).FullSubcategory)

variable (R : Type u) [CommRing R] [IsLocalRing R]

end Module.FiniteLengthDeterminant
