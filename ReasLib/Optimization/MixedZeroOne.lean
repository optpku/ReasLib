/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.MixedIntegerProgram

/-!
# Mixed zero-one linear sets

The mixed zero-one feasible region intersects a nonnegative linear
relaxation with the condition that each designated integer coordinate is
zero or one. This binary slice lies in the mixed-integer feasible region.
A program is mixed zero-one exactly when its original feasible region
equals that slice.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 1.1.
-/

open scoped Matrix MixedIntegerNotation

@[expose] public section

variable {m n p : ℕ}

/-- The binary slice of the nonnegative mixed linear feasible region determined by matrices `A`,
`G` and right-hand side `b`. -/
def mixedZeroOneLinearSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    Set (MixedRealPoint n p) :=
  lp_relaxation_feasible_set A G b ∩
    {xy | ∀ i : Fin n, xy.1 i = 0 ∨ xy.1 i = 1}

namespace mixedZeroOneLinearSet

/-- The defining equation for `mixedZeroOneLinearSet`. -/
theorem eq_inter_lpRelaxation
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    mixedZeroOneLinearSet A G b =
      lp_relaxation_feasible_set A G b ∩
        {xy | ∀ i : Fin n, xy.1 i = 0 ∨ xy.1 i = 1} :=
  rfl

end mixedZeroOneLinearSet

/-- Membership in `mixedZeroOneLinearSet A G b` is equivalent to the mixed linear inequalities,
binary first-block coordinates, and nonnegative second-block coordinates. -/
theorem mem_mixedZeroOneLinearSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (xy : MixedRealPoint n p) :
    xy ∈ mixedZeroOneLinearSet A G b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧
        (∀ i : Fin n, xy.1 i = 0 ∨ xy.1 i = 1) ∧
        0 ≤ xy.2 := by
  rw [mixedZeroOneLinearSet, Set.mem_inter_iff, mem_lp_relaxation_feasible_set_iff]
  constructor
  · rintro ⟨⟨hineq, -, hy_nonneg⟩, hx_binary⟩
    exact ⟨hineq, hx_binary, hy_nonneg⟩
  · rintro ⟨hineq, hx_binary, hy_nonneg⟩
    refine ⟨?_, hx_binary⟩
    refine ⟨hineq, ?_, hy_nonneg⟩
    intro i
    rcases hx_binary i with hxi | hxi
    · simp [hxi]
    · simp [hxi]

namespace MixedIntegerLinearProgram

/-- The mixed `0,1` feasible region determined by the coefficient data of `P`. -/
def mixedZeroOneFeasibleSet (P : MixedIntegerLinearProgram m n p) : Set (MixedRealPoint n p) :=
  mixedZeroOneLinearSet P.integerMatrix P.continuousMatrix P.rhs

/-- The P-level mixed `0,1` feasible region unfolds to the coefficient-data construction. -/
theorem mixedZeroOneFeasibleSet_eq_mixedZeroOneLinearSet
    (P : MixedIntegerLinearProgram m n p) :
    P.mixedZeroOneFeasibleSet =
      mixedZeroOneLinearSet P.integerMatrix P.continuousMatrix P.rhs :=
  rfl

/-- Membership in `P.mixedZeroOneFeasibleSet` is equivalent to its inequalities, binary
first-block coordinates, and nonnegative second-block coordinates. -/
theorem mem_mixedZeroOneFeasibleSet_iff
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    xy ∈ P.mixedZeroOneFeasibleSet ↔
      P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
        (∀ i : Fin n, xy.1 i = 0 ∨ xy.1 i = 1) ∧
        0 ≤ xy.2 := by
  simpa [mixedZeroOneFeasibleSet] using
    mem_mixedZeroOneLinearSet_iff P.integerMatrix P.continuousMatrix P.rhs xy

/-- Every point in `P.mixedZeroOneFeasibleSet` belongs to the mixed-integer feasible set of `P`. -/
theorem mixedZeroOneFeasibleSet_subset_feasibleSet
    (P : MixedIntegerLinearProgram m n p) :
    P.mixedZeroOneFeasibleSet ⊆ P.feasibleSet := by
  intro xy hxy
  rw [P.mem_feasibleSet_iff_mem_mixed_integer_lattice]
  rw [P.mem_mixedZeroOneFeasibleSet_iff] at hxy
  rcases hxy with ⟨hineq, hx_binary, hy_nonneg⟩
  have hx_nonneg : 0 ≤ xy.1 := by
    intro i
    rcases hx_binary i with hxi | hxi
    · simp [hxi]
    · simp [hxi]
  refine ⟨hineq, hx_nonneg, hy_nonneg, ?_⟩
  rw [mem_mixed_integer_lattice_exists_iff]
  refine ⟨fun i ↦ if xy.1 i = 0 then 0 else 1, ?_⟩
  funext i
  rcases hx_binary i with hxi | hxi
  · simp [hxi]
  · simp [hxi]

/-- `P` is mixed `0,1` when its feasible set equals the canonical mixed `0,1` region. -/
def IsMixedZeroOne (P : MixedIntegerLinearProgram m n p) : Prop :=
  P.feasibleSet = P.mixedZeroOneFeasibleSet

/-- `P` is mixed `0,1` exactly when feasible membership has the defining mixed `0,1` form. -/
theorem isMixedZeroOne_iff
    (P : MixedIntegerLinearProgram m n p) :
    P.IsMixedZeroOne ↔
      ∀ xy : MixedRealPoint n p,
        xy ∈ P.feasibleSet ↔
          P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
            (∀ i : Fin n, xy.1 i = 0 ∨ xy.1 i = 1) ∧
            0 ≤ xy.2 := by
  constructor
  · intro hP xy
    rw [hP]
    exact P.mem_mixedZeroOneFeasibleSet_iff xy
  · intro hP
    ext xy
    rw [P.mem_mixedZeroOneFeasibleSet_iff]
    exact hP xy

/-- `P` is mixed `0,1` exactly when every feasible point lies in its canonical mixed `0,1`
feasible region. -/
theorem isMixedZeroOne_iff_feasibleSet_subset_mixedZeroOneFeasibleSet
    (P : MixedIntegerLinearProgram m n p) :
    P.IsMixedZeroOne ↔ P.feasibleSet ⊆ P.mixedZeroOneFeasibleSet := by
  constructor
  · intro hP
    rw [hP]
  · intro hP
    exact Set.Subset.antisymm hP P.mixedZeroOneFeasibleSet_subset_feasibleSet

end MixedIntegerLinearProgram
