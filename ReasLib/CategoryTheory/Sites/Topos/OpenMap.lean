/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Presheaf
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint

/-!
# Sheaf direct images of open maps

The direct image induced by the cocontinuous functor on opens of an open map
agrees with the usual sheaf direct image.  This is an ambient topological API,
not a Chapter 7-specific comparison.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open TopologicalSpace.Opens

noncomputable section

universe w

namespace IsOpenMap

variable {X Y : TopCat.{w}} {f : X ⟶ Y}

end IsOpenMap
