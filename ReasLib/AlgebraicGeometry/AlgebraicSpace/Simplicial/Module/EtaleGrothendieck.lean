/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.ShrinkYoneda

/-! # Small charts and module sheaves on a simplicial étale site -/

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleModuleDerived

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

end AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleModuleDerived

end
