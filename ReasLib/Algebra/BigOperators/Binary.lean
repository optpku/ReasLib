/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite sums of binary values

A sum of values that are zero or one on a finite set counts the entries equal to one.
For real-valued coordinates, the sum also equals the cardinality of the nonzero support
on that set, cast to the reals.
-/

@[expose] public section

noncomputable section

namespace Finset

variable {ι : Type*}

/-- The sum of binary coordinates is the cardinality of their
nonzero support. -/
lemma sum_eq_card_filter_of_binary
    [Fintype ι] [DecidableEq ι]
    (S : Finset ι)
    (x : ι → ℝ)
    (hx : ∀ i ∈ S, x i = 0 ∨ x i = 1) :
    S.sum x = ((S.filter fun i ↦ x i ≠ 0).card : ℝ) := by
  -- Replace each binary coordinate by the indicator of its nonzero support.
  calc
    S.sum x = S.sum fun i ↦ if x i ≠ 0 then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rcases hx i hi with hxi | hxi
      · simp [hxi]
      · simp [hxi]
    _ = ((S.filter fun i ↦ x i ≠ 0).card : ℝ) :=
      (Finset.natCast_card_filter (fun i : ι ↦ x i ≠ 0) S).symm

/-- The sum of values that are zero or one on a finite set equals the cast cardinality of the
subset where the value is one. -/
lemma sum_eq_card_filter_eq_one_of_binary
    {R : Type*} [AddCommMonoidWithOne R] [DecidableEq R]
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    s.sum f = ((s.filter fun i ↦ f i = 1).card : R) := by
  calc
    s.sum f = s.sum (fun i ↦ if f i = 1 then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      split
      next h => exact h
      next h => exact (hf i hi).resolve_right h
    _ = _ := Finset.sum_boole (fun i ↦ f i = 1) s

end Finset
