/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Point.FromSite
public import ReasLib.CategoryTheory.Sites.Types.Point

/-!
# Factoring a site point through the canonical type site

The fiber functor of a point is continuous for the jointly-surjective topology
on `Type`. This module packages the resulting morphism of topoi and its
comparison with the point obtained directly from the site point. The
continuity and left-exactness assertions are separate Prop-valued interfaces;
all point, functor, and isomorphism data remain explicit.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite Functor

universe u v w

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.FiberToTypes

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CategoryTheory.GrothendieckTopology.Point.FiberToTypes
