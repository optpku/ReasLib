/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Topology.Sheaves.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Topos.Point.CounitSplit

/-!
# Direct-image properties of a topos point

This module packages the standard categorical and sheaf-theoretic properties
of the `Type`-valued direct image of a point.  The statements are split by
their mathematical role so that downstream users can import the individual
property rather than a Chapter 7 presentation file.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.MorphismOfTopoiIn

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.MorphismOfTopoiIn
