/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Defs

/-!
# Sums and maxima of nonnegative reals

The sum of a nonempty finite family of nonnegative reals lies between its
maximum and its cardinality times the maximum. If the maximum is positive,
the ratio of the sum to the maximum lies in the closed interval from one
to the cardinality.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace NNReal

variable {m : ℕ} [NeZero m]

/-- The maximum of a nonempty finite family of nonnegative reals is at most its sum. -/
lemma sup'_le_sum_univ (a : Fin m → NNReal) :
    Finset.univ.sup' Finset.univ_nonempty a ≤ ∑ i, a i := by
  -- Choose an index where the finite supremum is attained.
  rcases
      Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin m)))
        Finset.univ_nonempty a with
    ⟨i, -, hi⟩
  rw [hi]
  -- The selected term is one summand of the full sum.
  simpa using
    (Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin m)))
      (f := a)
      (fun j _ ↦ show 0 ≤ a j from bot_le)
      (Finset.mem_univ i))

/-- The sum of a nonempty finite family of nonnegative reals is at most its cardinality
times its maximum. -/
lemma sum_le_card_nsmul_sup'_univ (a : Fin m → NNReal) :
    ∑ i, a i ≤
      ((Finset.univ : Finset (Fin m)).card : ℕ) •
        Finset.univ.sup' Finset.univ_nonempty a := by
  -- Bound each summand by the finite supremum and sum those pointwise bounds.
  simpa using
    (Finset.sum_le_card_nsmul
      (s := (Finset.univ : Finset (Fin m)))
      (f := a)
      (n := Finset.univ.sup' Finset.univ_nonempty a)
      (fun i _ ↦
        Finset.le_sup' (s := (Finset.univ : Finset (Fin m))) (f := a)
          (Finset.mem_univ i)))

/-- For a finite family of nonnegative reals with positive maximum, the sum divided by
the maximum lies between one and the number of terms. -/
theorem sum_div_max_mem_Icc
    (a : Fin m → NNReal)
    (hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty a) :
    (∑ i, a i) / (Finset.univ.sup' Finset.univ_nonempty a) ∈ Set.Icc (1 : NNReal) m := by
  rw [Set.mem_Icc]
  constructor
  · -- Divide the lower sandwich bound `M ≤ ∑ i, a i` by the positive maximum `M`.
    rw [one_le_div hmax_pos]
    exact sup'_le_sum_univ a
  · -- Divide the upper sandwich bound `∑ i, a i ≤ m * M` by the same positive maximum `M`.
    rw [div_le_iff₀ hmax_pos]
    calc
      ∑ i, a i ≤
          ((Finset.univ : Finset (Fin m)).card : ℕ) •
            Finset.univ.sup' Finset.univ_nonempty a :=
        sum_le_card_nsmul_sup'_univ a
      _ =
          (((Finset.univ : Finset (Fin m)).card : NNReal) *
            Finset.univ.sup' Finset.univ_nonempty a) := by
            rw [nsmul_eq_mul]
      _ = (m : NNReal) * Finset.univ.sup' Finset.univ_nonempty a := by
            simp [Finset.card_univ, Fintype.card_fin]

end NNReal

end
