/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Weakly
public import ReasLib.Topology.Algebra.TensorProduct.CompletedRing
public import Mathlib.Topology.Algebra.Algebra

/-!
# Weakly adic completed tensor products

If `algebraMap B A` and `algebraMap B C` are continuous maps of linearly
topologized rings and `A`, `C` are weakly pre-adic, then the completed tensor
`Completed B A C` is weakly adic.
-/

@[expose] public section

universe u

namespace Algebra.TensorProduct.Completed

variable {B A C : Type u}
variable [CommRing B] [CommRing A] [CommRing C]
variable [Algebra B A] [Algebra B C]
variable [TopologicalSpace B] [TopologicalSpace A] [TopologicalSpace C]

end Algebra.TensorProduct.Completed
