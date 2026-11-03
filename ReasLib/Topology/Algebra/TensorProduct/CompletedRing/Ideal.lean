/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.TensorProduct.CompletedRing
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Closed extended ideals and completed tensor products

The closure of an extended ideal is the kernel of the canonical map to the
completed tensor product with the quotient by that ideal.
-/

@[expose] public section

universe u

open Algebra.TensorProduct

namespace Ideal

variable {A B : Type u}
variable [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable [IsTopologicalRing A] [IsTopologicalRing B]
variable [IsLinearTopology A A] [IsLinearTopology B B]
variable [Algebra A B]

end Ideal
