/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Cohomology

/-!
# Component and Zariski cohomology of a simplicial space

Typed checks of cohomology on the diagram-open site and on its components.
-/

@[expose] public section

open CategoryTheory Opposite TopCat
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})

#check (CategoryTheory.SimplicialObject.zariskiCohomologyFunctor X :
    ∀ (n : ℕ)
    [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})],
    Sheaf (zariskiTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{v})

#check (CategoryTheory.SimplicialObject.zariskiCohomology X :
    ∀ (F : Sheaf (zariskiTopology X) AddCommGrpCat.{u})
    [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})]
    (n : ℕ), AddCommGrpCat.{v})

#check (CategoryTheory.SimplicialObject.zariskiCohomologyFunctor_obj X :
    ∀ (F : Sheaf (zariskiTopology X) AddCommGrpCat.{u})
    (n : ℕ)
    [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})],
    (zariskiCohomologyFunctor X n).obj F =
      (Sheaf.functorH (zariskiTopology X) n).obj F)

end CategoryTheory.SimplicialObject
