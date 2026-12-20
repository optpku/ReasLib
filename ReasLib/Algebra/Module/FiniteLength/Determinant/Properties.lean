/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Object properties for the finite-length determinant construction -/

@[expose] public section

open CategoryTheory

universe u v

namespace Module.FiniteLengthDeterminant.Properties

/-- The property of a module object that its underlying module has finite length. -/
def moduleProperty (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsFiniteLength R M

/-- The property of a vector-space object that its dimension is exactly one. -/
def lineProperty (κ : Type u) [Field κ] : ObjectProperty (ModuleCat.{v} κ) :=
  fun L ↦ Module.finrank κ L = 1

end Module.FiniteLengthDeterminant.Properties
