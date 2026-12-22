/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Basic

/-!
# Negative coordinates of a finite family

Both mixed-integer rounding and divergence formulas select coordinates
by their sign. No enumeration of the index type is needed.
-/

@[expose] public section

namespace Finset

variable {ι α : Type*} [Fintype ι] [Zero α] [LinearOrder α]

/-- Indices where a finite family takes a strictly negative value. -/
def negativeIndices (f : ι → α) : Finset ι :=
  univ.filter fun i ↦ f i < 0

/-- Test for membership by evaluating the family at the given index. -/
theorem mem_negativeIndices_iff (f : ι → α) (i : ι) :
    i ∈ negativeIndices f ↔ f i < 0 := by
  simp [negativeIndices]

end Finset
