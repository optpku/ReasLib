/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Defs.Filter
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Minimal specialization points of a subset of an algebraic space

This file defines the points of a subset of `|X|` that admit no strict
generalization inside that subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

namespace minimalSpecializationPoints

end minimalSpecializationPoints

end AlgebraicGeometry.AlgebraicSpace
