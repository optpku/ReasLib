/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.LeadingPrincipalMinors
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.NonrecursiveCriterion

/-!
# LU Existence

The square subtype-induction driver establishes no-pivot LU factorization under
recursive pivot readiness by Schur-complement descent. Over a field, the
determinant-style criterion, the Schur-descendant criterion, and nonvanishing
proper leading principal minors each give a sufficient condition.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

section Target

variable {R : Type*} [DivisionRing R]

/-- The matrix of a square state admits an LU factorization if it is recursively
pivot-ready. -/
def LU_P (x : SquareUniverse R) : Prop :=
  LURecursivePivotReady x.A → HasLU x.A

/-- The matrix of a positive square state admits an LU factorization if it is
recursively pivot-ready. -/
def LU_P_sub (x_sub : PosSquareUniverse R) : Prop :=
  LU_P (x_sub : SquareUniverse R)

/-- The conditional LU goal on a positive square state agrees with the goal on
its underlying square state. -/
@[simp] theorem lu_P_compat (x_sub : PosSquareUniverse R) :
    LU_P_sub x_sub ↔ LU_P (x_sub : SquareUniverse R) :=
  Iff.rfl

/-- If a square state has no positive representative or its dimension measure
is at most the base threshold, its matrix is zero-dimensional and admits an
LU factorization. -/
theorem lu_base_univ (x : SquareUniverse R) :
    ((∀ (x_sub : PosSquareUniverse R), (x_sub : SquareUniverse R) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      LU_P x := by
  intro hx _hReady
  exact base_lu_zero_dim_sq
    (squareSubtypeBaseDimEqZero x hx)

/-- The Schur-complement reduction strategy together with its descent and
factorization laws for the conditional LU goal. -/
noncomputable def lu_strategy_data : SquareStrategyData R LU_P :=
  mkSquareStrategyData
    lu_strategy_core
    lu_strategy_proof

/-- Square subtype-induction data for conditional LU factorization, assembled
from the zero-dimensional base case and the Schur-complement strategy. -/
noncomputable def lu_framework_inst : SquareSubtypeInductionInstance R :=
  mkSquareSubtypeInductionInstanceFromStrategy
    LU_P
    lu_base_univ
    lu_strategy_data

/-- A recursively pivot-ready square matrix over a division ring is a product
of a unit lower triangular matrix and an upper triangular matrix, in that order. -/
theorem exists_lu_of_noPivotReady
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R)
    (hA : LURecursivePivotReady A) :
    HasLU A := by
  have hP :
      (lu_framework_inst : SquareSubtypeInductionInstance R).P
        (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := lu_framework_inst) (A := A)
  exact hP hA

end Target

section PublicCriterion

variable {R : Type*} [Field R]

/-- A matrix indexed by `Fin n` over a field is a product of a unit lower triangular
matrix and an upper triangular matrix if its leading principal minors of orders
`0 < k < n` are nonzero. -/
theorem exists_lu_of_nonzeroProperLeadingPrincipalMinors
    {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (hA : Matrix.HasNonzeroProperLeadingPrincipalMinors A) :
    HasLU A :=
  exists_lu_of_noPivotReady A
    (luRecursivePivotReady_of_nonzeroProperLeadingPrincipalMinors A hA)

/-- A square matrix over a field is a product of a unit lower triangular matrix
and an upper triangular matrix if every matrix reachable by zero or more LU
Schur-complement steps has a nonzero head pivot whenever its dimension is at least two. -/
theorem exists_lu_of_nonzeroLUSchurPivots
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R)
    (hA : HasNonzeroLUSchurPivots A) :
    HasLU A :=
  exists_lu_of_noPivotReady A
    ((hasNonzeroLUSchurPivots_iff_recursivePivotReady (A := A)).1 hA)

/--
A square matrix over a field is a product of a unit lower triangular matrix and
an upper triangular matrix if the leading `1 × 1` block at each step of
Schur-complement descent has nonzero determinant. The descent stops in dimension
at most one, where the criterion imposes no condition. The determinant criterion
is equivalent to the recursive pivot readiness used by square subtype induction.
-/
theorem exists_lu
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R)
    (hA : HasNoZeroLUPivots A) :
    HasLU A :=
  exists_lu_of_noPivotReady A
    ((hasNoZeroLUPivots_iff_recursivePivotReady (A := A)).1 hA)

end PublicCriterion

end MatDecompFormal.Instances
