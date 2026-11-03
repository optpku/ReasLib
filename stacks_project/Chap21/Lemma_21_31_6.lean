/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.GrothendieckTopology

/- Lemma 21.31.6 (09X3), clause (1): the pullback-section rule is a qc sheaf. -/

/- Lemma 21.31.6 (09X3), clause (2): the rule is the Zariski inverse-image sheaf and its
identity-site direct image comparison is canonical. -/

/- Lemma 21.31.6 (09X3), clause (3): the topology-comparison inverse image agrees with the qc
pullback-section sheaf through a canonical map. -/

