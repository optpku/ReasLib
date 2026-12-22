/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample

/-!
# Finite locally free coherent modules

This file defines the object property `CoherentCompletion.finiteLocallyFree` on
coherent modules over a scheme. It holds when the underlying sheaf of modules is
finite locally free, so locally it is a finite direct sum of copies of the
structure sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentCompletion

/-- The object property of coherent modules whose underlying module sheaf is finite locally free. -/
def finiteLocallyFree (X : Scheme.{u}) :
    ObjectProperty (RingedSpace.Coh X.toRingedSpace) :=
  fun E ↦ SheafOfModules.IsFiniteLocallyFree E.obj

variable {X : Scheme.{u}} [IsNoetherian X]

end AlgebraicGeometry.Scheme.CoherentCompletion
