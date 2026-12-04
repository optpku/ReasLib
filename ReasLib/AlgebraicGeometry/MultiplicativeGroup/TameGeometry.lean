/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameDegree
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Tame geometry of the multiplicative group

This module re-exports the tame degree interface for the multiplicative group,
where the normalization uses geometric Frobenius and the profinite completion
of the integers. It also re-exports closed subgroups of topological groups.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.PreGaloisCategory
noncomputable section
open ProfiniteGrp (hatZ hatZNatCast)
universe u

namespace MultiplicativeGroupTame

variable (p : ℕ) [Fact p.Prime]

end MultiplicativeGroupTame
