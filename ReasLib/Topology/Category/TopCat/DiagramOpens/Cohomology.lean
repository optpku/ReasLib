/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component

/-!
# Component and Zariski cohomology of a simplicial space

Functorial cohomology of an abelian sheaf on the Zariski site of a simplicial
topological space, and of its degree-`p` components.
-/

@[expose] public section

open CategoryTheory Opposite TopCat
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})

/-- The functor sending an abelian sheaf `F` on `X_Zar` to the cohomology
`H^n(X_Zar, F)`. -/
def zariskiCohomologyFunctor (n : ℕ)
    [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})] :
    Sheaf (zariskiTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{v} :=
  Sheaf.functorH (zariskiTopology X) n

/-- The cohomology group `H^n(X_Zar, F)` of an abelian sheaf on the Zariski site of
a simplicial topological space. -/
abbrev zariskiCohomology (F : Sheaf (zariskiTopology X) AddCommGrpCat.{u})
    [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})]
    (n : ℕ) : AddCommGrpCat.{v} :=
  (zariskiCohomologyFunctor X n).obj F

/-- Evaluating the Zariski cohomology functor is `Sheaf.functorH` on `X_Zar`. -/
theorem zariskiCohomologyFunctor_obj (F : Sheaf (zariskiTopology X) AddCommGrpCat.{u})
    (n : ℕ)
    [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})] :
    (zariskiCohomologyFunctor X n).obj F =
      (Sheaf.functorH (zariskiTopology X) n).obj F :=
  rfl

end CategoryTheory.SimplicialObject
