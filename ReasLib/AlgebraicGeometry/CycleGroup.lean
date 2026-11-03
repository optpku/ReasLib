/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.LocallyFiniteSum

/-!
# Cycles of fixed dimension

This file provides the additive group of cycles of a fixed dimension, its locally finite sums,
and pushforward along quasicompact morphisms.
-/

@[expose] public section

open CategoryTheory Function Set Topology

noncomputable section

universe u v

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

namespace CycleGroup

end CycleGroup

end AlgebraicGeometry
