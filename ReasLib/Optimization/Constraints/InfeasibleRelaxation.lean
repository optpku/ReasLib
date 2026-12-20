/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
# Maximal infeasible relaxations of integer inequalities

Suppose a finite system of integer-valued inequalities is infeasible and
deleting any single row makes it feasible. There are nonnegative integer
increments to the bounds that leave the system infeasible. For each row,
some point exceeds its relaxed bound by exactly one and satisfies all other
relaxed bounds, so increasing any one bound further restores feasibility.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped BigOperators

namespace IntegerSlack

/-- In an infeasible family of integral inequalities, a point satisfying
all rows other than `i` has strictly positive slack at `i`. -/
lemma omitted_pos_of_infeasible
    {ι X : Type*}
    (slack : ι → X → ℤ)
    (hinfeasible : ¬ ∃ x : X, ∀ i : ι, slack i x ≤ 0)
    {i : ι}
    {x : X}
    (hx : ∀ j : ι, j ≠ i → slack j x ≤ 0) :
    0 < slack i x := by
  -- Otherwise this same point would satisfy every row, including the omitted one.
  by_contra hnot
  apply hinfeasible
  refine ⟨x, ?_⟩
  intro j
  by_cases hji : j = i
  · subst hji
    exact le_of_not_gt hnot
  · exact hx j hji

/-- A finite minimally infeasible family of integer-valued slacks has a
maximal nonnegative infeasible relaxation. For each row there is a witness whose slack is one
unit above that row’s relaxed bound and at most the relaxed bounds on every other row. -/
lemma exists_infeasible_relaxation_with_tight_witnesses
    {ι X : Type*}
    [Fintype ι]
    (slack : ι → X → ℤ)
    (hinfeasible : ¬ ∃ x : X, ∀ i : ι, slack i x ≤ 0)
    (hdeleted : ∀ i : ι, ∃ x : X, ∀ j : ι, j ≠ i → slack j x ≤ 0) :
    ∃ q : ι → ℕ,
      (¬ ∃ x : X, ∀ i : ι, slack i x ≤ (q i : ℤ)) ∧
        ∀ i : ι, ∃ x : X,
          slack i x = (q i : ℤ) + 1 ∧
            ∀ j : ι, j ≠ i → slack j x ≤ (q j : ℤ) := by
  classical
  choose w hw using hdeleted
  let cap : ι → ℕ := fun i ↦ Int.toNat (slack i (w i))
  have hcap (i : ι) : (cap i : ℤ) = slack i (w i) := by
    -- Deleted feasibility forces the owned slack to be positive, so `toNat` loses no data.
    have hpos : 0 < slack i (w i) :=
      omitted_pos_of_infeasible slack hinfeasible (hw i)
    simp [cap, Int.toNat_of_nonneg hpos.le]
  let Relaxation := (i : ι) → Fin (cap i + 1)
  let relaxationInfeasible : Relaxation → Prop :=
    fun q ↦ ¬ ∃ x : X, ∀ i : ι, slack i x ≤ ((q i : ℕ) : ℤ)
  let boundedInfeasible : Finset Relaxation :=
    Finset.univ.filter relaxationInfeasible
  let zeroRelaxation : Relaxation :=
    fun i ↦ ⟨0, Nat.zero_lt_succ (cap i)⟩
  have hzeroInfeasible : relaxationInfeasible zeroRelaxation := by
    -- The zero relaxation is precisely the original infeasible system.
    intro hzeroFeasible
    apply hinfeasible
    rcases hzeroFeasible with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro i
    simpa [zeroRelaxation] using hx i
  have hzeroMem : zeroRelaxation ∈ boundedInfeasible := by
    simp [boundedInfeasible, hzeroInfeasible]
  obtain ⟨q, hqMem, hqMax⟩ :=
    boundedInfeasible.exists_max_image
      (fun r : Relaxation ↦ ∑ i : ι, (r i : ℕ)) ⟨zeroRelaxation, hzeroMem⟩
  have hqInfeasible : relaxationInfeasible q := by
    simpa [boundedInfeasible] using hqMem
  have hq_lt_cap (i : ι) : (q i : ℕ) < cap i := by
    have hq_le : (q i : ℕ) ≤ cap i := Nat.le_of_lt_succ (q i).isLt
    by_contra hnot
    have hqi : (q i : ℕ) = cap i := Nat.le_antisymm hq_le (not_lt.mp hnot)
    apply hqInfeasible
    refine ⟨w i, ?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      have hiEq : slack i (w i) = ((q i : ℕ) : ℤ) := by
        calc
          slack i (w i) = (cap i : ℤ) := (hcap i).symm
          _ = ((q i : ℕ) : ℤ) := by rw [hqi]
      exact hiEq.le
    · have hjNonneg : (0 : ℤ) ≤ ((q j : ℕ) : ℤ) := by omega
      exact (hw i j hji).trans hjNonneg
  have htight :
      ∀ i : ι, ∃ x : X,
        slack i x = ((q i : ℕ) : ℤ) + 1 ∧
          ∀ j : ι, j ≠ i → slack j x ≤ ((q j : ℕ) : ℤ) := by
    intro i
    have hsuccBound : (q i : ℕ) + 1 < cap i + 1 := by
      exact Nat.add_lt_add_right (hq_lt_cap i) 1
    let qUp : Relaxation :=
      Function.update q i ⟨(q i : ℕ) + 1, hsuccBound⟩
    have hqUpNotInfeasible : ¬ relaxationInfeasible qUp := by
      intro hqUpInfeasible
      have hqUpMem : qUp ∈ boundedInfeasible := by
        simp [boundedInfeasible, hqUpInfeasible]
      have hsumLe := hqMax qUp hqUpMem
      have hsumLt :
          (∑ j : ι, (q j : ℕ)) < ∑ j : ι, (qUp j : ℕ) := by
        refine Finset.sum_lt_sum ?_ ?_
        · intro j hj
          by_cases hji : j = i
          · subst hji
            simp [qUp]
          · simp [qUp, hji]
        · refine ⟨i, Finset.mem_univ i, ?_⟩
          simp [qUp]
      exact (not_lt_of_ge hsumLe) hsumLt
    have hqUpFeasible :
        ∃ x : X, ∀ j : ι, slack j x ≤ ((qUp j : ℕ) : ℤ) := by
      by_contra hnot
      exact hqUpNotInfeasible hnot
    rcases hqUpFeasible with ⟨x, hx⟩
    have hiUpper : slack i x ≤ ((q i : ℕ) : ℤ) + 1 := by
      simpa [qUp] using hx i
    have hiNotLower : ¬ slack i x ≤ ((q i : ℕ) : ℤ) := by
      intro hiLower
      apply hqInfeasible
      refine ⟨x, ?_⟩
      intro j
      by_cases hji : j = i
      · subst hji
        exact hiLower
      · simpa [qUp, hji] using hx j
    refine ⟨x, ?_, ?_⟩
    · omega
    · intro j hji
      simpa [qUp, hji] using hx j
  refine ⟨fun i ↦ (q i : ℕ), ?_, ?_⟩
  · simpa [relaxationInfeasible] using hqInfeasible
  · exact htight

end IntegerSlack
