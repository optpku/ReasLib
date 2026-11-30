/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Category.TopCat.StableSubset

/-!
# Basic inverse-limit results for spectral spaces

This module provides compactness and nonemptiness results for diagrams of spectral spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology

universe u v w

noncomputable section

variable {I : Type v} [Category.{w} I]
variable {F : I ⥤ TopCat.{max u v}}
variable [∀ i, SpectralSpace (F.obj i)]

section

variable [IsCofiltered I]

end
