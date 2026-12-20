/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SetFamily
public import ReasLib.Combinatorics.SimpleGraph.IntersectionGraph
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Set packing as a stable-set problem

The intersection graph of a Boolean matrix has columns as vertices, with
two distinct columns adjacent if a row contains a true entry in both.
A binary vector packs the row supports exactly when its support is a
stable set of this graph.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.1.
-/

open scoped BigOperators

public section

namespace Matrix

section SetPacking

variable {m n : ℕ}

/-- The family of row supports of a Boolean matrix, indexed by its rows. -/
def rowSupportFamily (A : Matrix (Fin m) (Fin n) Bool) : Fin m → Finset (Fin n) :=
  fun i ↦ Finset.univ.filter fun j ↦ A i j = true

/-- A column belongs to a row support exactly when the matrix entry is true. -/
theorem mem_rowSupportFamily_iff
    {A : Matrix (Fin m) (Fin n) Bool} {i : Fin m} {j : Fin n} :
    j ∈ A.rowSupportFamily i ↔ A i j = true := by
  simp [rowSupportFamily]

/-- The set-packing family associated with the row supports of a Boolean matrix. -/
abbrev setPackingFamily (A : Matrix (Fin m) (Fin n) Bool) : Set (Fin n → ℤ) :=
  SetFamilyOptimization.packingFeasibleSet A.rowSupportFamily

/-- Membership in the matrix set-packing family is binary together with row-support inequalities. -/
theorem mem_setPackingFamily_iff
    {A : Matrix (Fin m) (Fin n) Bool} {x : Fin n → ℤ} :
    x ∈ A.setPackingFamily ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧
        ∀ i, (A.rowSupportFamily i).sum x ≤ 1 := by
  exact SetFamilyOptimization.mem_packingFeasibleSet_iff

end SetPacking

end Matrix

namespace SimpleGraph

section StableSetFamily

variable {V : Type*}

/-- The family of binary integer vectors whose support is independent in a simple graph. -/
def stableSetFamily (G : SimpleGraph V) : Set (V → ℤ) :=
  {x | (∀ v, x v = 0 ∨ x v = 1) ∧ G.IsIndepSet (Function.support x)}

/-- Membership in the stable-set family is binary together with support independence. -/
theorem mem_stableSetFamily_iff
    {G : SimpleGraph V} {x : V → ℤ} :
    x ∈ G.stableSetFamily ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧ G.IsIndepSet (Function.support x) := Iff.rfl

/-- A binary integer vector has independent support exactly when adjacent endpoint coordinates have sum at most one. -/
theorem isIndepSet_support_iff_forall_adj_sum_le_one
    (G : SimpleGraph V) (x : V → ℤ) (hbin : ∀ v, x v = 0 ∨ x v = 1) :
    G.IsIndepSet (Function.support x) ↔
      ∀ ⦃u v : V⦄, G.Adj u v → x u + x v ≤ 1 := by
  constructor
  · intro hInd u v hAdj
    rcases hbin u with huZero | huOne
    · rcases hbin v with hvZero | hvOne <;> omega
    · rcases hbin v with hvZero | hvOne
      · omega
      · have huMem : u ∈ Function.support x :=
          Function.mem_support.mpr (huOne.trans_ne one_ne_zero)
        have hvMem : v ∈ Function.support x :=
          Function.mem_support.mpr (hvOne.trans_ne one_ne_zero)
        exact (hInd huMem hvMem hAdj.ne) hAdj |>.elim
  · intro hBound
    rw [SimpleGraph.isIndepSet_iff]
    intro u huMem v hvMem huv hAdj
    have huOne : x u = 1 := (hbin u).resolve_left huMem
    have hvOne : x v = 1 := (hbin v).resolve_left hvMem
    have hSum := hBound hAdj
    omega

/-- Membership in the stable-set family is binary together with the adjacent endpoint sum inequalities. -/
theorem mem_stableSetFamily_iff_forall_adj
    {G : SimpleGraph V} {x : V → ℤ} :
    x ∈ G.stableSetFamily ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → x u + x v ≤ 1 := by
  rw [mem_stableSetFamily_iff]
  apply and_congr_right
  intro hbin
  exact isIndepSet_support_iff_forall_adj_sum_le_one G x hbin

end StableSetFamily

end SimpleGraph

namespace Matrix

section SetPacking

variable {m n : ℕ}

/-- A binary integer-valued function sums to the cardinality of its one-valued coordinates on a finite set. -/
lemma binarySum_eq_cardFilterEqOne
    {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ)
    (hx01 : ∀ a, x a = 0 ∨ x a = 1) :
    s.sum x = ((s.filter fun a ↦ x a = 1).card : ℤ) := by
  calc
    s.sum x = ∑ a ∈ s, if x a = 1 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rcases hx01 a with hzero | hone
      · simp [hzero]
      · simp [hone]
    _ = ((s.filter fun a ↦ x a = 1).card : ℤ) := by
      simp

/-- Matrix row-support packing vectors are exactly binary vectors supported on a stable set of the intersection graph. -/
theorem mem_setPackingFamily_iff_mem_stableSetFamily
    {A : Matrix (Fin m) (Fin n) Bool} {x : Fin n → ℤ} :
    x ∈ A.setPackingFamily ↔ x ∈ (Matrix.intersectionGraph A).stableSetFamily := by
  rw [mem_setPackingFamily_iff, SimpleGraph.mem_stableSetFamily_iff]
  constructor
  · rintro ⟨hbin, hrows⟩
    refine ⟨hbin, ?_⟩
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv huv hAdj
    have huOne : x u = 1 := (hbin u).resolve_left hu
    have hvOne : x v = 1 := (hbin v).resolve_left hv
    rcases (intersectionGraph_adj_iff A).mp hAdj with ⟨_, i, hiu, hiv⟩
    have huRow : u ∈ A.rowSupportFamily i := mem_rowSupportFamily_iff.mpr hiu
    have hvRow : v ∈ A.rowSupportFamily i := mem_rowSupportFamily_iff.mpr hiv
    have hPairSubset : {u, v} ⊆ A.rowSupportFamily i := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwu | hwv
      · rwa [hwu]
      · rwa [hwv]
    have hNonnegative :
        ∀ w ∈ A.rowSupportFamily i, w ∉ ({u, v} : Finset (Fin n)) → 0 ≤ x w := by
      intro w _ _
      rcases hbin w with hwZero | hwOne
      · omega
      · omega
    have hPairLeRow : ({u, v} : Finset (Fin n)).sum x ≤ (A.rowSupportFamily i).sum x :=
      Finset.sum_le_sum_of_subset_of_nonneg hPairSubset hNonnegative
    have hRowBound := hrows i
    simp [huv, huOne, hvOne] at hPairLeRow
    omega
  · rintro ⟨hbin, hIndep⟩
    refine ⟨hbin, ?_⟩
    intro i
    have hcard :
        (A.rowSupportFamily i |>.filter fun j ↦ x j = 1).card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr ?_
      intro u v hu hv
      rcases Finset.mem_filter.mp hu with ⟨huRow, huOne⟩
      rcases Finset.mem_filter.mp hv with ⟨hvRow, hvOne⟩
      by_contra huv
      have huSupport : u ∈ Function.support x :=
        Function.mem_support.mpr (huOne.trans_ne one_ne_zero)
      have hvSupport : v ∈ Function.support x :=
        Function.mem_support.mpr (hvOne.trans_ne one_ne_zero)
      have hiu : A i u = true := mem_rowSupportFamily_iff.mp huRow
      have hiv : A i v = true := mem_rowSupportFamily_iff.mp hvRow
      have hAdj : (intersectionGraph A).Adj u v :=
        (intersectionGraph_adj_iff A).mpr ⟨huv, i, hiu, hiv⟩
      exact (hIndep huSupport hvSupport huv hAdj).elim
    rw [binarySum_eq_cardFilterEqOne (A.rowSupportFamily i) x hbin]
    exact_mod_cast hcard

/-- Matrix set-packing vectors form exactly the stable-set family of the intersection graph. -/
theorem setPackingFamily_eq_stableSetFamily
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    A.setPackingFamily = (Matrix.intersectionGraph A).stableSetFamily := by
  ext x
  exact mem_setPackingFamily_iff_mem_stableSetFamily

end SetPacking

end Matrix
