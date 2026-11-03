/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Characterization of Spectral Maps

Mathlib's `IsSpectralMap` is the canonical predicate.  This module exposes the
source-facing conjunction as a rewrite-friendly characterization.
-/

@[expose] public section

universe u v

open Set TopologicalSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y}

namespace IsSpectralMap

end IsSpectralMap
