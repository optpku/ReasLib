/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.SpectralSequence
import StacksCheckRecall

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

/- Lemma 85.2.10: component cohomology is the first page of a spectral sequence
starting at page zero and converging to Zariski cohomology, functorially in the
abelian coefficient sheaf. -/

end CategoryTheory.SimplicialObject
