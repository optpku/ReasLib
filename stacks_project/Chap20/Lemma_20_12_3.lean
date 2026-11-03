/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.Bridge
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Flasque
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

/- Lemma 20.12.3 (09SY): a flasque abelian sheaf has zero positive-degree cohomology on every
open.  The canonical instance API and the source-facing explicit-hypothesis bridge are owned by
`ReasLib.Topology.Sheaf.Cohomology.Bridge`; the module-valued specialization is in the companion
ReasLib leaf. -/

