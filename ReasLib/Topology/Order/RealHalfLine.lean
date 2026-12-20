/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real

/-!
# The nonnegative real half-line

`Real.HalfLine` is the subtype of nonnegative real numbers with its inherited order and
topology. The natural numbers embed as a closed discrete subspace. The module also names
the left endpoint zero, the intervals from zero to a natural number, and their right
endpoints as elements of those intervals.
-/

@[expose] public section

namespace Real

/-- The nonnegative real half-line, with its subtype topology and order. -/
abbrev HalfLine : Type := Set.Ici (0 : ℝ)

namespace HalfLine

/-- The natural numbers embedded in the nonnegative real half-line. -/
abbrev natCast (n : ℕ) : HalfLine :=
  ⟨n, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n⟩

/-- The natural numbers form a closed discrete subspace of the nonnegative real half-line. -/
theorem isClosedEmbedding_natCast : Topology.IsClosedEmbedding natCast := by
  apply (isClosed_Ici.isClosedEmbedding_subtypeVal.of_comp_iff).mp
  exact Nat.isClosedEmbedding_coe_real

/-- The left endpoint of the nonnegative real half-line. -/
abbrev zero : HalfLine := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩

/-- The nonnegative real half-line is inhabited by its left endpoint. -/
instance : Inhabited HalfLine := ⟨zero⟩

/-- The compact interval from zero to the natural number `n` in the nonnegative real half-line. -/
abbrev natInterval (n : ℕ) : Set HalfLine := Set.Icc zero (natCast n)

/-- The right endpoint of the interval from zero to the natural number `n`. -/
def natIntervalRight (n : ℕ) : natInterval n :=
  ⟨natCast n, Set.right_mem_Icc.2 (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)⟩

end HalfLine

end Real
