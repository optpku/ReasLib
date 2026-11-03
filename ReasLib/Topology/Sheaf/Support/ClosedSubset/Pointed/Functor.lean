/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Pointed.Kernel
import Mathlib.Tactic.CrossRefAttribute

/-!
# The pointed sections-with-support functor

The ambient kernel functor is restricted to the closed subspace. Its functoriality is inherited
from the categorical kernel, so no separate map construction is needed.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport.Pointed

variable {X : TopCat.{u}} {Z : Set X}

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport.Pointed

end
