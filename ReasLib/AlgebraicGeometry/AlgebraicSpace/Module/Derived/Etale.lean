/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ProjectionFormula
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.CellModel
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback.CellModel

/-! # Unbounded derived modules on small étale sites -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleDerived

variable {S : Scheme.{u}}

variable {X Y : AlgebraicSpace S} (π : X ⟶ Y)
variable {A : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
  {B : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}

end AlgebraicGeometry.AlgebraicSpace.EtaleDerived
