/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Cohomology
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FiniteAbutment

/-!
# The cohomological spectral sequence of a simplicial topological space

Component cohomology forms the first page of a coefficient-functorial spectral
sequence with finite abutment to cohomology on the diagram-open Zariski site.
-/

@[expose] public section

open CategoryTheory Opposite TopCat
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})
variable [HasSheafify (zariskiTopology X) AddCommGrpCat.{u}]
variable [HasExt.{v} (Sheaf (zariskiTopology X) AddCommGrpCat.{u})]
variable [∀ n : ℕ, HasSheafify (Opens.grothendieckTopology (X.obj (op ⦋n⦌))) AddCommGrpCat.{u}]
variable [∀ n : ℕ, HasExt.{v} (Sheaf (Opens.grothendieckTopology (X.obj (op ⦋n⦌))) AddCommGrpCat.{u})]

end CategoryTheory.SimplicialObject
