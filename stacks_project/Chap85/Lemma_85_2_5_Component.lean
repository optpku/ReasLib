/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u}) (n : ℕ)

#check (component X n : Opens (X.obj (op ⦋n⦌)) ⥤ DiagramOpens X)
#check (TopCat.DiagramOpens.fiber_obj X (op ⦋n⦌) :
  ∀ U : Opens (X.obj (op ⦋n⦌)),
    (DiagramOpens.fiber X (op ⦋n⦌)).obj U = DiagramOpens.ofOpens X (op ⦋n⦌) U)

end CategoryTheory.SimplicialObject
