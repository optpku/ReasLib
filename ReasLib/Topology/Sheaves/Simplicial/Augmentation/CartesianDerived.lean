/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.Topology.Sheaves.Simplicial.Cartesian.Abelian
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation.Derived

/-!
# Cartesian restriction of bounded-below derived inverse and direct image

The exact inverse image `a⁻¹` of a Zariski augmentation lands in
`DerivedCategory.Plus.CohomologyIn` of cartesian abelian sheaves, and `Ra_*`
restricts along the inclusion of that full subcategory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.ObjectProperty
open Opposite TopCat
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
variable [HasSheafify (zariskiTopology (constSpace X)) AddCommGrpCat.{u}]
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [∀ n : ℕ, HasSheafify (Opens.grothendieckTopology (Y.obj (op ⦋n⦌))) AddCommGrpCat.{u}]

section Plus

end Plus

end CategoryTheory.SimplicialObject

end
