/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Sections
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.FiniteLocallyFreeStage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample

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
