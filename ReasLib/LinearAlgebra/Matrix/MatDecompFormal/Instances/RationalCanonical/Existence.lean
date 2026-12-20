/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.Direct

/-!
# Rational Canonical Form by Square-Matrix Descent

Square-matrix descent gives similarity to a block diagonal of companion matrices
of monic positive-degree polynomials, conditional on a uniform
`RationalCanonicalStepOracle`. After a similarity transform, the oracle certifies
that rational-canonical similarity of the tail obtained by deleting the least
index lifts to the whole transformed matrix.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/--
A square matrix has rational-canonical form if it lies outside the image of
the positive square subtype or its dimension is at most zero. Either
condition forces its index type to be empty.
-/
theorem rationalCanonical_base_univ
    {K : Type v} [Field K] (x : SquareUniverse K) :
    ((∀ (x_sub : PosSquareUniverse K), (x_sub : SquareUniverse K) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      RationalCanonical_P x := by
  intro hx
  have hzero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  exact @base_rationalCanonical_empty K x.ι inferInstance inferInstance inferInstance
    inferInstance (Fintype.card_eq_zero_iff.mp hzero) x.A

/--
Packages the least-index descent strategy and its correctness laws for
rational-canonical similarity using a uniform step oracle over `K`.
-/
noncomputable def rationalCanonical_strategy_data
    (K : Type v) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        RationalCanonicalStepOracle K ι) :
    SquareStrategyData K RationalCanonical_P :=
  mkSquareStrategyData
    (rationalCanonical_strategy_core K oracle)
    (rationalCanonical_strategy_proof oracle)

/--
Assembles an explicit square subtype induction driver for rational-canonical
similarity from the dimension-zero base case and oracle-based least-index descent.
-/
noncomputable def rationalCanonical_framework_inst
    (K : Type v) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        RationalCanonicalStepOracle K ι) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstanceFromStrategy
    RationalCanonical_P
    rationalCanonical_base_univ
    (rationalCanonical_strategy_data K oracle)

/--
Suppose a step oracle is supplied for every nonempty finite linearly ordered
index type with decidable equality in the universe of `ι`. For each input it
supplies a similarity transform and certifies that rational-canonical similarity
of the transformed matrix's least-index tail lifts to the full transformed matrix.
Then any square matrix `A` over `K` indexed by the finite linearly ordered type `ι`
with decidable equality satisfies `A = P * C * Pinv` for two-sided inverses `P`
and `Pinv` and a matrix `C` that is, after reindexing, block diagonal with
companion blocks of monic polynomials of positive degree.
-/
theorem exists_rational_canonical_matrix_framework
    {K : Type v} [Field K]
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        RationalCanonicalStepOracle K κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A := by
  have hP :
      (rationalCanonical_framework_inst K oracle).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := rationalCanonical_framework_inst K oracle) A
  exact hP

end MatDecompFormal.Instances
