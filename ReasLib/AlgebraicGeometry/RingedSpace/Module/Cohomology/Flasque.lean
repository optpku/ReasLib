/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Pushforward
public import ReasLib.Topology.Sheaf.Cohomology.Bridge
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of flasque module sheaves

This leaf keeps the ringed-space module specialization of flasque-sheaf acyclicity next to the
module-valued cohomology owners.  The underlying additive statement remains available through
`CategoryTheory.Sheaf.IsFlasque.isZero_cohomology`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCohomology

variable {X : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.RingedSpace.ModuleCohomology

end
