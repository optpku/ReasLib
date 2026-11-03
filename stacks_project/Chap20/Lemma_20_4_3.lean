/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology
public import ReasLib.Topology.Sheaf.Abelian
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace CategoryTheory

variable {X : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
variable (H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-
Lemma 20.4.3 (02FQ): for an abelian sheaf `H` on a topological space, the canonical map
from isomorphism classes of `H`-torsors to `H.H 1` is bijective.

This is the opens-site specialization of the reusable site-level classification map.
-/

end CategoryTheory
