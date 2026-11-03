/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.Topology.Specialization.Dimension

/-!
# Rational equivalence and Chow groups

This file defines locally finite sums of pushed-forward principal cycles, rational equivalence,
and Chow groups of cycles of a fixed dimension.
-/

@[expose] public section

open CategoryTheory Function Set Topology

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace RationalEquivalence

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

end RationalEquivalence

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

end AlgebraicGeometry
