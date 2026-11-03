/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.WeakIdealCompletion
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Kernels of maps into completed quotients
-/

@[expose] public section

open TopologicalRing

noncomputable section

universe u

namespace TopologicalRing.weakIdealCompletion

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsWeaklyAdmissibleRing A]

end TopologicalRing.weakIdealCompletion
