/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SetFamily
public import ReasLib.LinearAlgebra.Matrix.Incidence
public import ReasLib.Optimization.SetPacking
public import ReasLib.Optimization.SetPartitioning
public import ReasLib.Optimization.SetCovering

/-!
# Incidence-matrix formulations for set families

For a family of finite sets, multiplying its incidence matrix by a binary
selection vector gives the number of selected elements in each row. The packing,
partitioning, and covering feasible sets therefore agree with their matrix
formulations, whose row sums are respectively at most, equal to, and at least one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.
-/

public section

namespace SetFamilyOptimization

/-- The family-side packing feasible region equals the matrix-side region for its incidence matrix. -/
theorem packingFeasibleSet_eq_incidenceMatrix
    {row col : Type} [Fintype col] [DecidableEq col]
    (family : row → Finset col) :
    packingFeasibleSet family =
      SetPacking.feasibleSet (Matrix.incidenceMatrix family) := by
  ext x
  rw [mem_packingFeasibleSet_iff, SetPacking.mem_feasibleSet_iff]
  constructor
  · rintro ⟨hbinary, hrows⟩
    refine ⟨hbinary, ?_⟩
    rw [Pi.le_def]
    intro i
    simpa only [Matrix.incidenceMatrix_mulVec_apply, Pi.one_apply] using hrows i
  · rintro ⟨hbinary, hmatrix⟩
    refine ⟨hbinary, ?_⟩
    rw [Pi.le_def] at hmatrix
    intro i
    simpa only [Matrix.incidenceMatrix_mulVec_apply, Pi.one_apply] using hmatrix i

/-- The family-side partitioning feasible region equals the matrix-side region for its incidence matrix. -/
theorem partitioningFeasibleSet_eq_incidenceMatrix
    {row col : Type} [Fintype col] [DecidableEq col]
    (family : row → Finset col) :
    partitioningFeasibleSet family =
      SetPartitioning.feasibleSet (Matrix.incidenceMatrix family) := by
  ext x
  rw [mem_partitioningFeasibleSet_iff, SetPartitioning.mem_feasibleSet_iff]
  constructor
  · rintro ⟨hbinary, hrows⟩
    refine ⟨hbinary, ?_⟩
    funext i
    simpa only [Matrix.incidenceMatrix_mulVec_apply, Pi.one_apply] using hrows i
  · rintro ⟨hbinary, hmatrix⟩
    refine ⟨hbinary, ?_⟩
    intro i
    simpa only [Matrix.incidenceMatrix_mulVec_apply, Pi.one_apply] using congrFun hmatrix i

/-- The family-side covering feasible region equals the matrix-side region for its incidence matrix. -/
theorem coveringFeasibleSet_eq_incidenceMatrix
    {row col : Type} [Fintype col] [DecidableEq col]
    (family : row → Finset col) :
    coveringFeasibleSet family =
      SetCovering.feasibleSet (Matrix.incidenceMatrix family) := by
  ext x
  rw [mem_coveringFeasibleSet_iff, SetCovering.mem_feasibleSet_iff]
  constructor
  · rintro ⟨hbinary, hrows⟩
    refine ⟨hbinary, ?_⟩
    rw [Pi.le_def]
    intro i
    simpa only [Matrix.incidenceMatrix_mulVec_apply, Pi.one_apply] using hrows i
  · rintro ⟨hbinary, hmatrix⟩
    refine ⟨hbinary, ?_⟩
    rw [Pi.le_def] at hmatrix
    intro i
    simpa only [Matrix.incidenceMatrix_mulVec_apply, Pi.one_apply] using hmatrix i

end SetFamilyOptimization

end
