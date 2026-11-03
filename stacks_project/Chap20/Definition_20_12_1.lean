/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Presheaf.Flasque
import StacksCheckRecall

@[expose] public section

/- Definition 20.12.1 (09SW): a presheaf of sets is flasque when every restriction map is
surjective.  The canonical root owner is the categorical Mathlib predicate. -/

@[stacks 09SW]
#check @TopCat.Presheaf.IsFlasque

