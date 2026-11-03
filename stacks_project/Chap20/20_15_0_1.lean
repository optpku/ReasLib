/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.Cech.ColimitComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

/- Lemma 20.15.0.1 (09UZ): global Cech cohomology is the colimit of the
open-cover refinement diagram.  The reusable owners are in
`TopCat.Sheaf.Cohomology.Cech`; this chapter entry is intentionally a recall
surface and introduces no chapter-local carrier or diagram. -/

#check @TopCat.Sheaf.Cohomology.Cech.liftedTargetCohomology

