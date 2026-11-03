/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameDegree
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.PreGaloisCategory
noncomputable section
open ProfiniteGrp (hatZ hatZNatCast)
universe u

namespace MultiplicativeGroupTame

variable (p : ℕ) [Fact p.Prime]

end MultiplicativeGroupTame
