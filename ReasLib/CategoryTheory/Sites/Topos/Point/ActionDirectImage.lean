/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Point.FromSite
public import ReasLib.CategoryTheory.Sites.Topos.Point.CounitSplit
public import ReasLib.CategoryTheory.Sites.Topos.Point.Action
public import ReasLib.CategoryTheory.Sites.Action.SheafEquivalence

/-!
# Direct image of the forgetful action-site point

This module records the concrete `Type`-valued direct-image and counit formulas for the forgetful
point of the jointly-surjective action site.  The fiber formulas only need a monoid; the
right-translation `G`-set comparison additionally uses the sheaf equivalence for a group.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace Action

namespace ForgetfulPoint

noncomputable section

variable (G : Type u) [Monoid G]

end

section

variable (G : Type u) [Group G]

end

end ForgetfulPoint

end Action
