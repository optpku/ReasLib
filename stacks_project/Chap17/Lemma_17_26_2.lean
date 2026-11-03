/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Invertible
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Determinant
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open SheafOfModules
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 17.26.2 (0FJN): on an arbitrary ringed space, the annihilator in `Λ(F)` of a flat
finitely presented module sheaf `F` is the determinant sheaf `det(F)`, and it is
tensor-invertible.  The exact ringed-space theorem and its reusable ringed-site owner are recalled
below. -/

/- On a locally ringed space the 0FJN conclusion upgrades to finite local freeness of rank one,
without adding a stalk-local hypothesis to the original arbitrary-ringed-space statement. -/

/- For a fixed-rank finite locally free module, the determinant comparison is explicit: its
forward map projects the determinant inclusion to top degree, and its inverse is the homogeneous
inclusion lifted through the determinant kernel. -/

