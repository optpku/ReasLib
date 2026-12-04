/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace

/-!
# Irreducible components and Krull dimension

This module re-exports Mathlib's results on Noetherian spaces and topological Krull dimension.
In a Noetherian space every closed subset is a finite union of irreducible closed subsets, and
there are finitely many irreducible components. In a sober space the irreducible components
correspond to the points of coheight zero in the specialization order.
-/

@[expose] public section

open TopologicalSpace

universe u

