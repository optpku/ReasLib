/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sort
public import ReasLib.Order.Rearrangement
import Mathlib.Data.List.GetD

/-!
# Decreasing rearrangement of real tuples

`Function.descendingRearrangement` sorts a tuple's coordinate list in weakly
decreasing order. It agrees with the construction that sorts the coordinate
indices and reverses their order. The resulting tuple is antitone, preserves
coordinatewise nonnegativity, and has dot product with any antitone tuple
at least as large as that of the original tuple.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

namespace Function

noncomputable section

variable {n : ℕ}

/-- The decreasing rearrangement of the coordinates of `x`, obtained by sorting the coordinate
list in weakly decreasing order and reading it back as a vector in `ℝ^n`. -/
def descendingRearrangement (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0)

scoped postfix:max "↓" => Function.descendingRearrangement

/-- Evaluating `descendingRearrangement x` returns the corresponding entry of the decreasingly
sorted coordinate list of `x`. -/
theorem descendingRearrangement_apply (x : Fin n → ℝ) (i : Fin n) :
    descendingRearrangement x i = (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0) := by
  rfl

/-- The list-based decreasing rearrangement agrees with the rearrangement obtained by sorting
and reversing the coordinate indices. -/
lemma descendingRearrangement_eq_tupleSort
    (x : Fin n → ℝ) :
    Function.descendingRearrangement x = _root_.descendingRearrangement x := by
  have hfun_antitone : Antitone (Function.descendingRearrangement x) := by
    let L := (List.ofFn x).mergeSort (· ≥ ·)
    have hpair : L.Pairwise (fun a b : ℝ ↦ a ≥ b) := by
      simpa [L] using
        (List.pairwise_mergeSort' (r := fun a b : ℝ ↦ a ≥ b) (List.ofFn x))
    have hanti_get : Antitone L.get := hpair.sortedGE.antitone_get
    intro i j hij
    have hiL : i.1 < L.length := by
      simpa [L] using i.2
    have hjL : j.1 < L.length := by
      simpa [L] using j.2
    rw [show Function.descendingRearrangement x i = L.get ⟨i.1, hiL⟩ by
      rw [Function.descendingRearrangement_apply]
      simpa [L] using (List.getD_eq_get L 0 ⟨i.1, hiL⟩)]
    rw [show Function.descendingRearrangement x j = L.get ⟨j.1, hjL⟩ by
      rw [Function.descendingRearrangement_apply]
      simpa [L] using (List.getD_eq_get L 0 ⟨j.1, hjL⟩)]
    exact hanti_get (by simpa using hij)
  have hfun_multiset :
      Multiset.map (Function.descendingRearrangement x) Finset.univ.val =
        Multiset.map x Finset.univ.val := by
    have hlist :
        ((List.ofFn (Function.descendingRearrangement x) : List ℝ) : Multiset ℝ) =
          (List.ofFn x : List ℝ) := by
      rw [show List.ofFn (Function.descendingRearrangement x) =
          (List.ofFn x).mergeSort (· ≥ ·) by
        apply List.ext_get
        · simp
        · intro k hk₁ hk₂
          have hkfin : k < n := by
            simpa using hk₁
          rw [show
              (List.ofFn (Function.descendingRearrangement x)).get ⟨k, hk₁⟩ =
                Function.descendingRearrangement x ⟨k, hkfin⟩ by
            simp]
          rw [Function.descendingRearrangement_apply]
          have hkL : k < ((List.ofFn x).mergeSort (· ≥ ·)).length := by
            simpa using hk₂
          rw [show ((List.ofFn x).mergeSort (· ≥ ·)).getD k 0 =
              ((List.ofFn x).mergeSort (· ≥ ·)).get ⟨k, hkL⟩ by
            simpa using
              (List.getD_eq_get ((List.ofFn x).mergeSort (· ≥ ·)) 0 ⟨k, hkL⟩)]]
      exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)
    simpa [Fin.univ_val_map] using hlist
  have htuple_multiset :
      Multiset.map (_root_.descendingRearrangement x) Finset.univ.val = Multiset.map x Finset.univ.val := by
    simpa [_root_.descendingRearrangement, Function.comp_assoc, Equiv.Perm.coe_mul] using!
      (multiset_map_comp_perm x (Tuple.sort x * Fin.revPerm))
  exact antitone_eq_of_multiset_eq hfun_antitone (_root_.descendingRearrangement_antitone x)
    (hfun_multiset.trans htuple_multiset.symm)

/-- The coordinates of a decreasing rearrangement form an antitone tuple. -/
theorem descendingRearrangement_antitone (x : Fin n → ℝ) :
    Antitone (descendingRearrangement x) := by
  rw [descendingRearrangement_eq_tupleSort]
  exact _root_.descendingRearrangement_antitone x

/-- Rearranging `x` in decreasing order can only increase its dot product with an antitone
tuple `y`. -/
theorem dotProduct_le_descendingRearrangement (x y : Fin n → ℝ) (hy : Antitone y) :
    dotProduct x y ≤ dotProduct (descendingRearrangement x) y := by
  have hy_sorted : _root_.descendingRearrangement y = y := by
    apply antitone_eq_of_multiset_eq (_root_.descendingRearrangement_antitone y) hy
    simpa [_root_.descendingRearrangement, comp_assoc, Equiv.Perm.coe_mul] using!
      (multiset_map_comp_perm y (Tuple.sort y * Fin.revPerm))
  simpa only [descendingRearrangement_eq_tupleSort, hy_sorted] using
    (_root_.dotProduct_le_descendingRearrangement (x := x) (y := y))

/-- The decreasing rearrangement of a pointwise nonnegative real tuple is pointwise
nonnegative. -/
theorem descendingRearrangement_nonneg (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ descendingRearrangement x i := by
  rw [descendingRearrangement_eq_tupleSort, _root_.descendingRearrangement_apply]
  exact hx _

end

end Function
