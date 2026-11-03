/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.WeakIdealCompletion
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Kernels of weak-ideal completion projections

Stage projections of weak-ideal completions are surjective. Over a weakly admissible
base, their kernels are closures of extended ideals and are open weak ideals of definition.
-/

@[expose] public section

noncomputable section

universe u

namespace TopologicalRing.weakIdealCompletion

variable {B A : Type u} [CommRing B] [TopologicalSpace B] [CommRing A] [Algebra B A]

variable [IsWeaklyAdmissibleRing B]

end TopologicalRing.weakIdealCompletion
