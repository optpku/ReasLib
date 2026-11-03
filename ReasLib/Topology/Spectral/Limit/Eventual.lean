/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.Limit.Basic

/-!
# Eventual properties in inverse systems of spectral spaces

This module records the eventual-stage criterion for inclusions between inverse images along
projections from a cofiltered spectral limit.
-/

@[expose] public section

open Set TopologicalSpace Topology CategoryTheory CategoryTheory.Limits

universe u v

section

variable {I : Type u} [Category.{v} I] [IsCofiltered I]

end
