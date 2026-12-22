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

These groupoids supply the source and target of the determinant functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Module.FiniteLengthDeterminant

/-- The groupoid of finite-length `R`-module objects and their isomorphisms. -/
abbrev ModuleCore (R : Type u) [CommRing R] :=
  Core ((Properties.moduleProperty.{u, v} R).FullSubcategory)

/-- The groupoid of one-dimensional `κ`-vector-space objects and their isomorphisms. -/
abbrev LineCore (κ : Type u) [Field κ] :=
  Core ((Properties.lineProperty.{u, v} κ).FullSubcategory)

end Module.FiniteLengthDeterminant
