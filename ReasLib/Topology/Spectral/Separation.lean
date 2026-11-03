/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Separation Alternatives in Spectral Spaces

This module records the spectral-space dichotomy between a common
specialization and separation by open neighborhoods.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X]

namespace SpectralSpace

end SpectralSpace
