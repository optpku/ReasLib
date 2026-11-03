/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.Limit.Basic
public import Mathlib.Topology.Constructible

/-!
# Constructible subsets of inverse limits of spectral spaces

This module gives stagewise descriptions of constructible subsets of limits of cofiltered spectral
diagrams.
-/

@[expose] public section

universe v w

open Set TopologicalSpace Topology CategoryTheory CategoryTheory.Limits

section

variable {J : Type v} [Category.{w} J] [IsCofiltered J]
variable {F : J ⥤ TopCat.{max v w}} {C : Cone F}
variable [∀ j : J, SpectralSpace (F.obj j)]

end
