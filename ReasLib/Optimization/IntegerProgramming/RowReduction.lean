/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.RowSupport
public import ReasLib.Optimization.SetPacking
public import ReasLib.Optimization.SetCovering
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Redundant rows in set packing and covering

In a binary constraint matrix, an inclusion-maximal row support implies all
packing constraints on its subsets. An inclusion-minimal row support implies
all covering constraints on its supersets. Keeping only the distinct maximal
supports for packing or the distinct minimal supports for covering preserves
both the binary feasible set and the unit-box linear relaxation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.14.
-/

open Matrix

public section

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

namespace SetPacking

/-- The standard linear relaxation of the packing set associated to a `0,1` matrix. -/
@[expose] def linearRelaxation (A : Matrix m n ℤ) : Set (n → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ i, realRowSum A i x ≤ 1}

omit [Fintype m] [DecidableEq n] in
/-- Membership in the packing relaxation means that every coordinate lies in `[0, 1]`
and each row satisfies its upper bound. -/
theorem mem_linearRelaxation_iff {A : Matrix m n ℤ} {x : n → ℝ} :
    x ∈ linearRelaxation A ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ i, realRowSum A i x ≤ 1 :=
  Iff.rfl

/-- For a zero-or-one matrix, retaining only its distinct inclusion-maximal row
supports preserves the binary packing feasible set. -/
theorem feasibleSet_eq_maximalSupportMatrix (A : Matrix m n ℤ) (hA : IsZeroOne A) :
    feasibleSet A = feasibleSet (maximalSupportMatrix A) := by
  -- Compare the two feasible sets pointwise, using support sums as their common normal form.
  ext x
  simp only [mem_feasibleSet_iff]
  change ((∀ j, x j = 0 ∨ x j = 1) ∧ ∀ i, integerRowSum A i x ≤ 1) ↔
    ((∀ j, x j = 0 ∨ x j = 1) ∧ ∀ s, integerRowSum (maximalSupportMatrix A) s x ≤ 1)
  constructor
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro s
    have hs : (s : Finset n) ∈ rowSupports A := (Finset.mem_filter.mp s.property).1
    obtain ⟨i, hi⟩ := exists_rowSupport_eq_of_mem_rowSupports A hs
    calc
      integerRowSum (maximalSupportMatrix A) s x = (s : Finset n).sum x := by
        simpa only [maximalSupportMatrix] using integerRowSum_ofRowSupports (maximalRowSupports A) s x
      _ = (rowSupport A i).sum x := congrArg (fun t : Finset n ↦ t.sum x) hi.symm
      _ = integerRowSum A i x := (integerRowSum_eq_sum_rowSupport A hA i x).symm
      _ ≤ 1 := hrows i
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro i
    obtain ⟨s, his⟩ := exists_maximalRowSupport_superset A i
    have hxnonneg (j : n) : 0 ≤ x j := by
      rcases hx j with hj | hj
      · simp [hj]
      · simp [hj]
    calc
      integerRowSum A i x = (rowSupport A i).sum x :=
        integerRowSum_eq_sum_rowSupport A hA i x
      _ ≤ (s : Finset n).sum x :=
        Finset.sum_le_sum_of_subset_of_nonneg his (fun j _ _ ↦ hxnonneg j)
      _ = integerRowSum (maximalSupportMatrix A) s x := by
        simpa only [maximalSupportMatrix] using
          (integerRowSum_ofRowSupports (maximalRowSupports A) s x).symm
      _ ≤ 1 := hrows s

/-- For a zero-or-one matrix, retaining only its distinct inclusion-maximal row
supports preserves the real box relaxation of the packing set. -/
theorem linearRelaxation_eq_maximalSupportMatrix (A : Matrix m n ℤ) (hA : IsZeroOne A) :
    linearRelaxation A = linearRelaxation (maximalSupportMatrix A) := by
  -- Retained maximal rows are original rows, and omitted rows lie below a retained support.
  ext x
  simp only [mem_linearRelaxation_iff]
  constructor
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro s
    have hs : (s : Finset n) ∈ rowSupports A := (Finset.mem_filter.mp s.property).1
    obtain ⟨i, hi⟩ := exists_rowSupport_eq_of_mem_rowSupports A hs
    calc
      realRowSum (maximalSupportMatrix A) s x = (s : Finset n).sum x := by
        simpa only [maximalSupportMatrix] using realRowSum_ofRowSupports (maximalRowSupports A) s x
      _ = (rowSupport A i).sum x := congrArg (fun t : Finset n ↦ t.sum x) hi.symm
      _ = realRowSum A i x := (realRowSum_eq_sum_rowSupport A hA i x).symm
      _ ≤ 1 := hrows i
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro i
    obtain ⟨s, his⟩ := exists_maximalRowSupport_superset A i
    calc
      realRowSum A i x = (rowSupport A i).sum x :=
        realRowSum_eq_sum_rowSupport A hA i x
      _ ≤ (s : Finset n).sum x :=
        Finset.sum_le_sum_of_subset_of_nonneg his (fun j _ _ ↦ (hx j).1)
      _ = realRowSum (maximalSupportMatrix A) s x := by
        simpa only [maximalSupportMatrix] using
          (realRowSum_ofRowSupports (maximalRowSupports A) s x).symm
      _ ≤ 1 := hrows s

end SetPacking

namespace SetCovering

/-- The standard linear relaxation of the covering set associated to a `0,1` matrix. -/
@[expose] def linearRelaxation (A : Matrix m n ℤ) : Set (n → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ i, 1 ≤ realRowSum A i x}

omit [Fintype m] [DecidableEq n] in
/-- Membership in the covering relaxation means that every coordinate lies in `[0, 1]`
and each row satisfies its lower bound. -/
theorem mem_linearRelaxation_iff {A : Matrix m n ℤ} {x : n → ℝ} :
    x ∈ linearRelaxation A ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ i, 1 ≤ realRowSum A i x :=
  Iff.rfl

/-- For a zero-or-one matrix, retaining only its distinct inclusion-minimal row
supports preserves the binary covering feasible set. -/
theorem feasibleSet_eq_minimalSupportMatrix (A : Matrix m n ℤ) (hA : IsZeroOne A) :
    feasibleSet A = feasibleSet (minimalSupportMatrix A) := by
  -- Compare covering constraints through the inclusion-minimal row supports.
  ext x
  simp only [mem_feasibleSet_iff]
  change ((∀ j, x j = 0 ∨ x j = 1) ∧ ∀ i, 1 ≤ integerRowSum A i x) ↔
    ((∀ j, x j = 0 ∨ x j = 1) ∧ ∀ s, 1 ≤ integerRowSum (minimalSupportMatrix A) s x)
  constructor
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro s
    have hs : (s : Finset n) ∈ rowSupports A := (Finset.mem_filter.mp s.property).1
    obtain ⟨i, hi⟩ := exists_rowSupport_eq_of_mem_rowSupports A hs
    calc
      1 ≤ integerRowSum A i x := hrows i
      _ = (rowSupport A i).sum x := integerRowSum_eq_sum_rowSupport A hA i x
      _ = (s : Finset n).sum x := congrArg (fun t : Finset n ↦ t.sum x) hi
      _ = integerRowSum (minimalSupportMatrix A) s x := by
        simpa only [minimalSupportMatrix] using
          (integerRowSum_ofRowSupports (minimalRowSupports A) s x).symm
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro i
    obtain ⟨s, hsi⟩ := exists_minimalRowSupport_subset A i
    have hxnonneg (j : n) : 0 ≤ x j := by
      rcases hx j with hj | hj
      · simp [hj]
      · simp [hj]
    calc
      1 ≤ integerRowSum (minimalSupportMatrix A) s x := hrows s
      _ = (s : Finset n).sum x := by
        simpa only [minimalSupportMatrix] using integerRowSum_ofRowSupports (minimalRowSupports A) s x
      _ ≤ (rowSupport A i).sum x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsi (fun j _ _ ↦ hxnonneg j)
      _ = integerRowSum A i x := (integerRowSum_eq_sum_rowSupport A hA i x).symm

/-- For a zero-or-one matrix, retaining only its distinct inclusion-minimal row
supports preserves the real box relaxation of the covering set. -/
theorem linearRelaxation_eq_minimalSupportMatrix (A : Matrix m n ℤ) (hA : IsZeroOne A) :
    linearRelaxation A = linearRelaxation (minimalSupportMatrix A) := by
  -- For nonnegative coordinates, the smaller support sum imposes the stronger lower bound.
  ext x
  simp only [mem_linearRelaxation_iff]
  constructor
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro s
    have hs : (s : Finset n) ∈ rowSupports A := (Finset.mem_filter.mp s.property).1
    obtain ⟨i, hi⟩ := exists_rowSupport_eq_of_mem_rowSupports A hs
    calc
      1 ≤ realRowSum A i x := hrows i
      _ = (rowSupport A i).sum x := realRowSum_eq_sum_rowSupport A hA i x
      _ = (s : Finset n).sum x := congrArg (fun t : Finset n ↦ t.sum x) hi
      _ = realRowSum (minimalSupportMatrix A) s x := by
        simpa only [minimalSupportMatrix] using
          (realRowSum_ofRowSupports (minimalRowSupports A) s x).symm
  · rintro ⟨hx, hrows⟩
    refine ⟨hx, ?_⟩
    intro i
    obtain ⟨s, hsi⟩ := exists_minimalRowSupport_subset A i
    calc
      1 ≤ realRowSum (minimalSupportMatrix A) s x := hrows s
      _ = (s : Finset n).sum x := by
        simpa only [minimalSupportMatrix] using realRowSum_ofRowSupports (minimalRowSupports A) s x
      _ ≤ (rowSupport A i).sum x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsi (fun j _ _ ↦ (hx j).1)
      _ = realRowSum A i x := (realRowSum_eq_sum_rowSupport A hA i x).symm

end SetCovering
