/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sober
public import ReasLib.Topology.LocallyClosed.FiniteUnion

/-!
# Finite Locally Closed Traces on Irreducible Sets

This module records the dense-trace API for finite unions of locally closed
subsets of an irreducible subspace.
-/

@[expose] public section

universe u

open Set Topology TopologicalSpace
open scoped Set.Notation

variable {X : Type u} [TopologicalSpace X]

