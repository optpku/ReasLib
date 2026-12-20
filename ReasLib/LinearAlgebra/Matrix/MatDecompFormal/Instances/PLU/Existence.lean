/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.PLU.Driver

/-!
# Existence of PLU Factorizations

Every square matrix over a division ring on a finite linearly ordered index
type with decidable equality admits a PLU factorization. For such a matrix `A`,
there are a permutation matrix `P`, a unit lower triangular matrix `L`, and
an upper triangular matrix `U` with `P * A = L * U`.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {ι : Type} {R : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [DivisionRing R]

/-- For a square matrix `A` over a division ring on a finite linearly ordered
index type with decidable equality, there are a permutation matrix `P`, a unit
lower triangular matrix `L`, and an upper triangular matrix `U` such that
`P * A = L * U`. -/
theorem exists_plu_decomposition (A : Matrix ι ι R) : HasPLU A := by
  by_cases h_sub : Subsingleton ι
  · exact base_plu_subsingleton A
  · let stepData : SquareStrategyData R PLU_P :=
      plu_strategy_data
    let inst : SquareSubtypeInductionInstance R :=
      mkSquareSubtypeInductionInstanceFromStrategy
        PLU_P
        plu_base_univ
        stepData
    have hP :
        inst.P (SquareUniverse.ofMatrix A) :=
      SquareSubtypeInductionInstance.prove_for_matrix
        (inst := inst) A
    exact hP

end MatDecompFormal.Instances
