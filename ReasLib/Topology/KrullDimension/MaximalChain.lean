/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension

/-!
# Topological Krull dimension

This module re-exports Mathlib's theory of topological Krull dimension, defined from chains
of irreducible closed subsets ordered by inclusion. The import provides dimension bounds for
subspaces, invariance under homeomorphisms, and results on coheight and irreducible components
in sober spaces.
-/

@[expose] public section

universe u

open TopologicalSpace Order

