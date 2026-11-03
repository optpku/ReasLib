/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree

@[expose] public section
open TopologicalSpace
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Modules
/-- The union of the open subsets on which a scheme module is free. -/
def freeLocus {X : Scheme.{u}} (F : X.Modules) : X.Opens :=
  sSup {U : X.Opens | SheafOfModules.IsFree (F.over U)}

end AlgebraicGeometry.Scheme.Modules
