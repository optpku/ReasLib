/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic

/-!
# Topological Properties of the Irreducible-Closed Soberification

This module transfers compactness, spectrality, and Noetherianity to the
soberification carried by `IrreducibleCloseds X`.
-/

@[expose] public section

universe u

open TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

namespace IrreducibleCloseds

end IrreducibleCloseds
