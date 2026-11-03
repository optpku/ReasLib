/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Adjunction
import StacksCheckRecall

/-!
# Lemma 17.6.3

The closed-subset pushforward/sections-with-support adjunction is directly provided by
`TopCat.Sheaf.ClosedSubset.SectionsWithSupport`.  The chapter no longer maintains a parallel
namespace or scoped notation for that API.
-/

#check TopCat.Sheaf.ClosedSubset.SectionsWithSupport.object
#check TopCat.Sheaf.ClosedSubset.SectionsWithSupport.sheaf

#check TopCat.Sheaf.ClosedSubset.SectionsWithSupport.subsheafMap
#check TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

universe u

/- Lemma 17.6.3 (01AZ) (1): pushforward from a closed subset is left adjoint to the sheaf of
sections supported on that subset. -/

/- Lemma 17.6.3 (01AZ) (2): pushforward from a closed subset preserves arbitrary colimits. -/

