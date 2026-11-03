/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Locally finite sums of algebraic cycles

This file constructs pointwise sums of locally finite families of algebraic cycles.
-/

@[expose] public section

open Function Set Topology TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Type u} [TopologicalSpace X]
variable {R : Type v} [AddCommMonoid R]
variable {ι : Type w}

end AlgebraicGeometry.AlgebraicCycle
