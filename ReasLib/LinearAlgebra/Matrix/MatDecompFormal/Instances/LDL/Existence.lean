/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LDL.Strategy

/-!
# Existence of LDL Factorizations

These results establish the positive-diagonal LDL factorization for positive
definite matrices in the trivial-star setting.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

open scoped ComplexOrder

section Presentation

variable {ι : Type*}

/--
Square-matrix induction driver for LDL factorization over a trivial-star
`RCLike` scalar type. It descends to the Schur complement at the least index,
reconstructs the factors from those of the Schur complement, and uses the
empty-index factorization as its base case.
-/
noncomputable def ldl_framework_inst {R : Type*} [RCLike R] [TrivialStar R] :
    SquareSubtypeInductionInstance R :=
  mkSquareSubtypeInductionInstanceFromStrategy
    LDL_P
    ldl_base_univ
    ldl_strategy_data

/--
A positive definite matrix `A` indexed by a finite linearly ordered type with
decidable equality over a trivial-star `RCLike` scalar type admits a factorization
`A = L * D * Lᵀ`, where `L` is unit lower triangular and `D` is diagonal with
strictly positive diagonal entries. The induction proceeds by Schur complements.
-/
theorem exists_ldl_decomposition
    {R : Type*} [RCLike R] [TrivialStar R]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R) (hA : A.PosDef) :
    HasLDLDecomposition A := by
  have hP :
      (ldl_framework_inst : SquareSubtypeInductionInstance R).P
        (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := ldl_framework_inst) A
  exact hP hA

end Presentation

end MatDecompFormal.Instances
