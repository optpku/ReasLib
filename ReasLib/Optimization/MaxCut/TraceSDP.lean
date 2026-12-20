/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.SemidefiniteProgramming
import ReasLib.LinearAlgebra.Matrix.PosSemidef.DiagonalDominance
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The max-cut semidefinite program in trace form

The primal maximizes `Tr(L X) / 4` over positive semidefinite matrices with
unit diagonal. Singleton diagonal matrices express the unit-diagonal
constraints in trace form. The dual minimizes the sum of the coordinates of
`y`, with positive semidefinite slack `diag(y) - L / 4`. The identity gives
strict primal feasibility, and for symmetric `L` a diagonally dominant slack
gives strict dual feasibility.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Chapter 10.
-/

open scoped BigOperators Matrix

@[expose] public section

namespace MaxCut.SDP

variable {n : ℕ}

/-- The trace constraint at index `i` for the unit diagonal is the matrix with a single 1
at `(i, i)`. -/
def constraintMatrix (n : ℕ) : Fin n → Matrix (Fin n) (Fin n) ℝ :=
  fun i ↦ Matrix.diagonal (Pi.single i 1)

/-- The right-hand side of every unit-diagonal trace constraint is 1. -/
def constraintRhs (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1

/-- The objective values of the primal semidefinite relaxation
`max {(1 / 4) Tr (L X) | X is positive semidefinite, X_ii = 1}` of max cut. -/
def primalObjectiveValues
    (L : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  sdp_primal_objective_values
    (constraintMatrix n)
    (constraintRhs n)
    ((1 / 4 : ℝ) • L)

/-- The dual of the semidefinite relaxation
`max {(1 / 4) Tr (L X) | X is positive semidefinite, X_ii = 1}` of max cut is the minimization
problem whose objective values are attained by vectors `y` with
`Matrix.diagonal y - (1 / 4) • L` positive semidefinite and objective `sum_i y i`. -/
def dualObjectiveValues
    (L : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  sdp_dual_objective_values
    (constraintMatrix n)
    (constraintRhs n)
    ((1 / 4 : ℝ) • L)

/-- The max-cut SDP primal problem is strictly feasible when one feasible matrix is positive
definite. -/
def PrimalStrictlyFeasible (n : ℕ) : Prop :=
  sdp_primal_strictly_feasible
    (constraintMatrix n)
    (constraintRhs n)

/-- The max-cut SDP dual problem is strictly feasible when one dual slack matrix is positive
definite. -/
def DualStrictlyFeasible
    (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  sdp_dual_strictly_feasible
    (constraintMatrix n)
    ((1 / 4 : ℝ) • L)

/-- Tracing a max-cut singleton constraint matrix against `X` recovers
the diagonal entry `X i i`. -/
lemma trace_constraintMatrix_mul
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix.trace (constraintMatrix n i * X) = X i i := by
  simp only [constraintMatrix, Matrix.diagonal_single, Matrix.trace_single_mul, one_smul]

/-- The weighted sum of the max-cut singleton constraint matrices is the
diagonal matrix with those weights on the diagonal. -/
lemma sum_smul_constraintMatrix
    (y : Fin n → ℝ) :
    (∑ i, y i • constraintMatrix n i) = Matrix.diagonal y := by
  simpa only [constraintMatrix, Matrix.diagonal_single, Matrix.smul_single, smul_eq_mul,
    mul_one] using Matrix.sum_single_eq_diagonal y

/-- For symmetric `L`, the diagonal vector `y i = 1 + (1 / 4) * ∑ j, |L i j|`
gives positive definite slack `Matrix.diagonal y - (1 / 4) • L`. -/
lemma dualCertificate_posDef
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsSymm) :
    let y : Fin n → ℝ := fun i ↦ 1 + (1 / 4 : ℝ) * ∑ j, |L i j|
    (Matrix.diagonal y - (1 / 4 : ℝ) • L).PosDef := by
  dsimp
  let rowAbs : Fin n → ℝ := fun i ↦ ∑ j, |L i j|
  -- Decompose the certificate into the identity plus a PSD diagonally dominant correction.
  have hslack : (Matrix.diagonal rowAbs - L).PosSemidef :=
    Matrix.posSemidef_diagonal_rowAbsSum_sub L hL
  have hscaled : ((1 / 4 : ℝ) • (Matrix.diagonal rowAbs - L)).PosSemidef :=
    Matrix.PosSemidef.smul hslack (by norm_num)
  have hdecomp :
      Matrix.diagonal (fun i ↦ 1 + (1 / 4 : ℝ) * rowAbs i) - (1 / 4 : ℝ) • L =
        (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 4 : ℝ) • (Matrix.diagonal rowAbs - L) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [rowAbs]
      ring
    · simp [rowAbs, hij]
  rw [hdecomp]
  -- The identity supplies the strict positivity; the correction term is only semidefinite.
  exact Matrix.PosDef.one.add_posSemidef hscaled

/-- Membership in `primalObjectiveValues L` is exactly the existence of a
positive-semidefinite matrix with diagonal `1` and the prescribed primal objective value. -/
theorem mem_primalObjectiveValues_iff
    (L : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    r ∈ primalObjectiveValues L ↔
      ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosSemidef ∧
          (∀ i, X i i = 1) ∧
            (1 / 4 : ℝ) * Matrix.trace (L * X) = r := by
  -- Unpack the generic SDP feasible-value characterization into the max-cut diagonal constraints.
  constructor
  · rintro ⟨X, hX, hobjective⟩
    rcases hX with ⟨hXpsd, hconstraints⟩
    refine ⟨X, hXpsd, ?_, ?_⟩
    · -- Each singleton trace constraint is exactly one diagonal entry of `X`.
      intro i
      simpa [constraintRhs, trace_constraintMatrix_mul] using hconstraints i
    · -- The generic trace objective becomes `(1 / 4) * Tr (L X)`.
      simpa [sdp_primal_objective, smul_mul_assoc] using hobjective
  · rintro ⟨X, hXpsd, hdiag, hobjective⟩
    refine ⟨X, ?_, ?_⟩
    · -- Repackage the diagonal equations as the generic SDP trace constraints.
      refine ⟨hXpsd, ?_⟩
      intro i
      simpa [constraintRhs, trace_constraintMatrix_mul] using hdiag i
    · -- The objective is the same trace after pulling out the scalar factor.
      simpa [sdp_primal_objective, smul_mul_assoc] using hobjective

/-- Membership in `dualObjectiveValues L` is exactly the existence of a dual vector
with positive-semidefinite slack and the prescribed dual objective value. -/
theorem mem_dualObjectiveValues_iff
    (L : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    r ∈ dualObjectiveValues L ↔
      ∃ y : Fin n → ℝ,
        (Matrix.diagonal y - (1 / 4 : ℝ) • L).PosSemidef ∧
          (∑ i, y i) = r := by
  -- Unpack the generic dual feasible-value characterization into the max-cut slack matrix.
  constructor
  · rintro ⟨y, hy, hobjective⟩
    refine ⟨y, ?_, ?_⟩
    · -- Summing the singleton constraint matrices gives the diagonal dual slack.
      simpa [sdp_dual_feasible_region, sdp_dual_slack, sum_smul_constraintMatrix] using hy
    · -- The generic dual objective is just the sum of the dual coordinates.
      simpa [sdp_dual_objective, constraintRhs] using hobjective
  · rintro ⟨y, hy, hobjective⟩
    refine ⟨y, ?_, ?_⟩
    · -- Repackage the max-cut dual slack as the generic SDP slack.
      simpa [sdp_dual_feasible_region, sdp_dual_slack, sum_smul_constraintMatrix] using hy
    · -- The right-hand side of every max-cut constraint is `1`.
      simpa [sdp_dual_objective, constraintRhs] using hobjective

/-- The identity matrix gives strict feasibility for the unit-diagonal primal SDP. -/
theorem primalStrictlyFeasible :
    PrimalStrictlyFeasible n := by
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ), Matrix.PosDef.one, ?_⟩
  -- The identity matrix is positive definite and satisfies the diagonal-equals-`1` constraints.
  intro i
  simpa [constraintRhs] using
    (trace_constraintMatrix_mul (n := n) (X := (1 : Matrix (Fin n) (Fin n) ℝ)) i)

/-- For a symmetric objective matrix `L`, the dual of the max-cut trace SDP is strictly
feasible. -/
theorem dualStrictlyFeasible
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsSymm) :
    DualStrictlyFeasible L := by
  let y : Fin n → ℝ := fun i ↦ 1 + (1 / 4 : ℝ) * ∑ j, |L i j|
  refine ⟨y, ?_⟩
  -- Use the diagonally dominant positive-definite certificate from the helper lemma.
  simpa [sdp_dual_slack, sum_smul_constraintMatrix, y] using
    (dualCertificate_posDef (n := n) L hL)

end MaxCut.SDP
