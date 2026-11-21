module

public import ReasLib.Optimization.IntegerProgramming.SetFamily
public import ReasLib.LinearAlgebra.Matrix.Incidence
public import ReasLib.Optimization.SetPacking
public import ReasLib.Optimization.SetPartitioning
public import ReasLib.Optimization.SetCovering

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
