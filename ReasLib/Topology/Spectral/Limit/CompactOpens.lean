/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.Limit.Constructible
public import ReasLib.Topology.Spectral.Limit.Eventual

/-!
# Compact open subsets of spectral inverse limits

This module gives descent and eventual-equality results for compact open subsets of cofiltered
limits of spectral spaces.
-/

@[expose] public section

universe u v w

open Set TopologicalSpace CategoryTheory CategoryTheory.Limits

section

variable {J : Type v} [Category.{w} J] [IsCofiltered J]
variable {F : J ⥤ TopCat.{max v w}} [∀ j : J, SpectralSpace (F.obj j)]

end
