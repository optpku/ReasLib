/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Maps.Spectral.Characterization

/-!
# Ranges of Spectral Maps

Range and image consequences of Mathlib's `IsSpectralMap` predicate.
-/

@[expose] public section

universe u v

open Set Topology TopologicalSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

namespace IsSpectralMap

end IsSpectralMap
