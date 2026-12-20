/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Spectral

/-!
# Singular Value Decomposition by Rectangular Descent

The rectangular induction driver combines the empty-dimension base cases with
one-step reduction, backward unitary transport, and lifting from the tail of a
block-ready matrix. The conditional SVD criteria accept several forms of
one-step data, and the spectral construction for `Aᴴ * A` supplies the head
basis data needed for unconditional existence.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/--
A rectangular complex matrix has an SVD if it lies outside the positive
rectangular subtype or its descent measure is at most the base bound. Under
either hypothesis the row or column index type is empty.
-/
theorem svd_base_univ (x : RectUniverse ℂ) :
    ((∀ (x_sub : PosRectUniverse ℂ), (x_sub : RectUniverse ℂ) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      SVD_P x := by
  intro hx
  rcases rectSubtypeBaseDimEqZero x hx with hrow | hcol
  · exact @base_svd_empty_rows x.ι x.κ inferInstance inferInstance inferInstance inferInstance
      (Fintype.card_eq_zero_iff.mp hrow) x.A
  · exact @base_svd_empty_cols x.ι x.κ inferInstance inferInstance inferInstance inferInstance
      (Fintype.card_eq_zero_iff.mp hcol) x.A

/--
Assemble the rectangular SVD strategy from a family of one-step two-sided
unitary oracles and its backward transport and head-tail lift laws.
-/
noncomputable def svd_strategy_data
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n)
    (hooks : SVDDescentHooks oracle) :
    RectStrategyData ℂ SVD_P :=
  mkRectStrategyData
    (svd_strategy_core oracle)
    (svd_strategy_proof oracle hooks)

/--
Construct the rectangular SVD induction driver from the empty-dimension base
case and the strategy specified by the oracle family and its backward transport
and head-tail lift laws.
-/
noncomputable def svd_framework_inst
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n)
    (hooks : SVDDescentHooks oracle) :
    RectSubtypeInductionInstance ℂ :=
  mkRectSubtypeInductionInstanceFromStrategy
    SVD_P
    svd_base_univ
    (svd_strategy_data oracle hooks)

/--
Every finite rectangular complex matrix has an SVD by rectangular descent
given a one-step similarity oracle family and its `SVDDescentHooks` record of
backward transport and head-tail lift laws.
-/
theorem exists_svd_framework
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n)
    (hooks : SVDDescentHooks oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  have hP :
      (svd_framework_inst oracle hooks).P (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := svd_framework_inst oracle hooks) A
  exact hP

/--
Every finite rectangular complex matrix has an SVD given a one-step similarity
oracle family. The standard descent laws transport the SVD back along a
two-sided unitary transformation and lift it from the tail of a block-ready
matrix.
-/
theorem exists_svd_framework_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  exact exists_svd_framework oracle (svd_descent_hooks oracle) A

/--
Every finite rectangular complex matrix has an SVD given a one-step oracle
that produces block-ready matrices by two-sided unitary transformations.
-/
theorem exists_svd_framework_blockOracle
    (blockOracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        SVDBlockReadyOracle p q)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  let oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        SVDSimilarityOracle p q :=
    fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        svdSimilarityOracleOfBlockReady p q (blockOracle (p := p) (q := q))
  exact exists_svd_framework_oracle oracle A

/--
Every finite rectangular complex matrix has an SVD given one-step head
singular-vector data of the form supplied by the `Aᴴ * A` spectral construction.
-/
theorem exists_svd_framework_headSingularVectorData
    (headData :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        SVDHeadSingularVectorData p q)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  let blockOracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        SVDBlockReadyOracle p q :=
    fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        svdBlockReadyOracleOfHeadSingularVectorData p q (headData (p := p) (q := q))
  exact exists_svd_framework_blockOracle blockOracle A

/--
Every finite rectangular complex matrix has an SVD given one-step orthonormal
left and right bases whose head vectors form a singular pair and whose
off-head components vanish.
-/
theorem exists_svd_framework_headBasisData
    (basisData :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        SVDHeadBasisData p q)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  let headData :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        SVDHeadSingularVectorData p q :=
    fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        svdHeadSingularVectorDataOfHeadBasisData p q (basisData (p := p) (q := q))
  exact exists_svd_framework_headSingularVectorData headData A

/--
Every finite rectangular complex matrix has an SVD. The spectral construction
for `Aᴴ * A` supplies the head singular-vector bases for rectangular descent.
-/
theorem exists_svd
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasSVD A := by
  exact exists_svd_framework_headBasisData
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        svdHeadBasisData p q)
    A

end MatDecompFormal.Instances
