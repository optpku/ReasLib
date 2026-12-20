/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sums of families of extended-real functions

`ERealFunction.familySum` takes the ordinary pointwise sum for a finite index type.
For an infinite index type it takes the pointwise supremum of sums over nonempty
finite subsets of indices. The resulting value is nonnegative wherever all summands
are nonnegative and is zero wherever all summands vanish.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open scoped BigOperators

universe u v

namespace ERealFunction

variable {H : Type u} {I : Type v}

/-- For a family of extended-real-valued functions, `nonemptyFinitePartialSums f x` is the set of
all finite nonempty partial sums of the values `f i x`. -/
def nonemptyFinitePartialSums (f : I → H → EReal) (x : H) : Set EReal :=
  Set.range
    (fun J : {s : Finset I // s.Nonempty} ↦ Finset.sum (J : Finset I) (fun i ↦ f i x))

/-- The pointwise sum of a family of extended-real-valued functions is the ordinary sum for a
finite index type and the supremum of the nonempty finite partial sums for an infinite index type. -/
noncomputable def familySum (f : I → H → EReal) : H → EReal :=
  by
    classical
    exact
      if hI : Finite I then
        fun x ↦ Finset.sum (@Finset.univ I (@Fintype.ofFinite I hI)) (fun i ↦ f i x)
      else
        fun x ↦ sSup (nonemptyFinitePartialSums f x)

/-- For an infinite index type, `familySum` is the pointwise supremum of the nonempty finite
partial sums. -/
theorem familySum_of_infinite (f : I → H → EReal) (hI : ¬ Finite I) :
    familySum f = fun x ↦ sSup (nonemptyFinitePartialSums f x) := by
  -- The infinite branch of the defining `if` is selected directly.
  classical
  unfold familySum
  by_cases h : Finite I
  · exact (hI h).elim
  · simp [h]

/-- For a finite index type, `familySum` is the usual finite pointwise sum. -/
theorem familySum_of_finite (f : I → H → EReal) [Finite I] :
    familySum f = (let _ : Fintype I := Fintype.ofFinite I; fun x ↦ ∑ i, f i x) := by
  -- The finite branch of the defining `if` is selected directly.
  classical
  unfold familySum
  by_cases h : Finite I
  · simp [h]
  · exact (h inferInstance).elim

/-- For an infinite index type, `familySum` is the indexed supremum of its nonempty
finite partial sums. -/
lemma familySum_eq_iSup_nonemptyFinitePartialSums (f : I → H → EReal) (hI : ¬ Finite I) :
    familySum f = fun x ↦
      ⨆ J : {s : Finset I // s.Nonempty}, Finset.sum (J : Finset I) (fun i ↦ f i x) := by
  -- Rewrite the defining `sSup` as an indexed supremum over the subtype of nonempty finite sets.
  rw [familySum_of_infinite f hI]
  ext x
  rw [nonemptyFinitePartialSums, sSup_range]

/-- If all values `f i x` are nonnegative, their family sum at `x` is nonnegative. -/
theorem familySum_nonneg (f : I → H → EReal) (x : H)
    (hf : ∀ i, 0 ≤ f i x) : 0 ≤ familySum f x := by
  classical
  by_cases hI : Finite I
  · rw [@familySum_of_finite H I f hI]
    exact Finset.sum_nonneg fun i _ ↦ hf i
  · rw [familySum_eq_iSup_nonemptyFinitePartialSums f hI]
    obtain ⟨i⟩ := @Infinite.nonempty I (not_finite_iff_infinite.mp hI)
    let J : {s : Finset I // s.Nonempty} := ⟨{i}, Finset.singleton_nonempty i⟩
    calc
      0 ≤ ∑ j ∈ (J : Finset I), f j x := Finset.sum_nonneg fun j _ ↦ hf j
      _ ≤ ⨆ K : {s : Finset I // s.Nonempty}, ∑ j ∈ (K : Finset I), f j x :=
        le_iSup (fun K : {s : Finset I // s.Nonempty} ↦ ∑ j ∈ (K : Finset I), f j x) J

/-- If all values `f i x` vanish, their family sum at `x` is zero. -/
theorem familySum_eq_zero (f : I → H → EReal) (x : H)
    (hf : ∀ i, f i x = 0) : familySum f x = 0 := by
  refine le_antisymm ?_ (familySum_nonneg f x fun i ↦ (hf i).symm.le)
  by_cases hI : Finite I
  · rw [@familySum_of_finite H I f hI]
    simp [hf]
  · rw [familySum_eq_iSup_nonemptyFinitePartialSums f hI]
    exact iSup_le fun J ↦ by simp [hf]

end ERealFunction
