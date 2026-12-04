/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Bases
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization

/-!
# Topological bases and minimal specialization points

This module re-exports the theory of topological bases and the definition and basic
properties of minimal specialization points in subsets of schemes. Such a point
admits no strict generalization within the subset, so specialization between two
minimal specialization points forces them to coincide.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
