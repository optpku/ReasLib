/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Topology
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Absolute
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint

import StacksCheckRecall

@[expose] public section

/-!
[stacks 0EWI]

Example 7.14.3 is the identity morphism of sites induced by an inclusion of Grothendieck
topologies.
-/

/- For the identity functor between the two topologies, this is the concrete inverse-image
functor obtained by sheafifying a sheaf for the coarser topology. -/

/- Its adjunction with the forgetful direct image identifies the left adjoint whose exactness is
recorded above. -/

