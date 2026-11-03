/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TamePoints
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiniteField.FrobeniusDegree
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.FieldTheory.Perfect

/-! Geometric-Frobenius normalization through the specified completion map. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.PreGaloisCategory
noncomputable section
open ProfiniteGrp (integerGroup hatZ hatZNatCast)

namespace MultiplicativeGroupTame

variable (p : ℕ) [Fact p.Prime]

end MultiplicativeGroupTame
