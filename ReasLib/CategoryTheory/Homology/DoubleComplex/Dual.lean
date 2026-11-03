/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Matress

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace HomologicalComplex₂

variable {k : Type u} [Field k]

/-- The double complex obtained by forgetting the scalar multiplication. -/
def forgetModule (K : HomologicalComplex₂ (ModuleCat.{u} k) (up ℤ) (up ℤ)) :
    HomologicalComplex₂ AddCommGrpCat.{u} (up ℤ) (up ℤ) :=
  (((forget₂ (ModuleCat.{u} k) AddCommGrpCat).mapHomologicalComplex (up ℤ)).mapHomologicalComplex
    (up ℤ)).obj K

namespace ModuleMatress

end ModuleMatress

end HomologicalComplex₂

end
