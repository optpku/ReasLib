/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension

/-!
# Topological Krull dimension

This module re-exports Mathlib's theory of topological Krull dimension, defined as the supremum
of the lengths of strict inclusion chains of irreducible closed subsets. The exported results
compare the dimension of a subspace with that of its ambient space, establish invariance under
homeomorphism, and relate irreducible components of sober spaces to points of coheight zero.
-/

@[expose] public section

universe u

