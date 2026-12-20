/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameDegreeExtension
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.ContinuousTrace

/-!
# Continuous trace data for the tame multiplicative group over a prime field

The closed-point families supply numerical trace data on the tame degree extension.
Geometric Frobenius acts by the inverse canonical prime unit on the geometric kernel.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open ProfiniteGrp.ContinuousTrace
noncomputable section

namespace MultiplicativeGroupTame
variable (p : ℕ) [Fact p.Prime]

/-- The closed-point family lifted to the universe of the tame degree extension. -/
abbrev liftedSourcePoints (d : ℕ+) : Type 1 := ULift.{1} (sourcePoints p d)

/-- Universe lifting preserves the cardinality of each geometric closed-point family. -/
theorem liftedSourcePoints_card (d : ℕ+) :
    Nat.card (liftedSourcePoints p d) = Nat.card (sourcePoints p d) :=
  Nat.card_congr Equiv.ulift

end MultiplicativeGroupTame
