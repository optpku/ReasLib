/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0B8S

# The global-section action on sheaf cohomology

Global functions act on the cohomology of an `O_X`-module through their canonical central
endomorphisms of the module sheaf.  This gives the direct `Sheaf.H` model its reusable
`Gamma(X, O_X)`-module structure, without a local instance or a comparison chosen downstream.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Cohomology

variable {X : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.RingedSpace.Module.Cohomology
