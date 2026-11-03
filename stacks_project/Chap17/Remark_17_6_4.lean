/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Pointed
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

universe u

/- Remark 17.6.4 (1): pushforward of pointed sheaves along the inclusion of a closed subset is
exact. -/

/- Remark 17.6.4 (2): pointed sections supported on a closed subset form a functor to pointed
sheaves on that subset. -/

/- The kernel description identifies its local sections with sections restricting to the
distinguished point on the open complement. -/

/- Remark 17.6.4 (3): the pointed sections-with-support functor is right adjoint to closed-subset
pushforward. -/

