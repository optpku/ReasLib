/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Support
import StacksCheckRecall

@[expose] public section

open TopCat TopologicalSpace

universe u

/- The support membership criterion is computed by the germ of the global unit section. -/

/- Lemma 17.5.3 (01AV): the support of a sheaf of rings is closed. -/

