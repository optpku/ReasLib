/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Spectral
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.UTV.Direct

/-!
# Rectangular triangular equivalence and UTV decomposition

Rectangular Gauss descent gives rank-normal factorizations with two-sided invertible
outer factors. The rectangular induction driver also assembles complex UTV decompositions
with unitary outer factors and an upper trapezoidal middle factor.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {R : Type u} [Semiring R]

/--
Over a semiring, a Gauss elimination step for every nonempty finite ordered rectangular
shape gives a factorization `A = P * T * Q` with two-sided invertible outer factors
and a rank-normal middle matrix `T`.
-/
theorem exists_triangular_equivalence_framework_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasTriangularEquivalence A := by
  exact hasTriangularEquivalence_of_gauss
    (exists_gauss_rank_normal_form_oracle oracle A)

/--
Over a division ring, elementary Gauss elimination gives a rectangular factorization
with two-sided invertible outer factors and a rank-normal middle matrix.
-/
theorem exists_triangular_equivalence
    {R : Type u} [DivisionRing R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasTriangularEquivalence A := by
  exact exists_triangular_equivalence_framework_oracle
    (R := R)
    (fun {p q} _ _ _ _ _ _ _ _ => gaussRankStepOracle R p q)
    A

/-- The rectangular descent base condition forces an empty row or column type,
so the matrix is zero and admits a unitary UTV decomposition. -/
theorem utv_base_univ (x : RectUniverse ℂ) :
    ((∀ (x_sub : PosRectUniverse ℂ), (x_sub : RectUniverse ℂ) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      UTV_P x := by
  intro hx
  have hzero : x.A = 0 := by
    apply Matrix.ext
    intro i j
    rcases rectSubtypeBaseDimEqZero x hx with hrow | hcol
    · have emptyRows : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp hrow
      exact (emptyRows.false i).elim
    · have emptyCols : IsEmpty x.κ := Fintype.card_eq_zero_iff.mp hcol
      exact (emptyCols.false j).elim
  change HasUTV x.A
  rw [hzero]
  exact hasUTV_zero

/-- Package the rectangular UTV strategy determined by the unitary step family
`oracle` with its matching backward transport and lower-right block lift laws in `hooks`. -/
noncomputable def utv_strategy_data
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        UTVSimilarityOracle m n)
    (hooks : UTVDescentHooks oracle) :
    RectStrategyData ℂ UTV_P :=
  mkRectStrategyData
    (utv_strategy_core oracle)
    (utv_strategy_proof oracle hooks)

/-- Assemble the rectangular induction driver for complex UTV decomposition from
the empty-axis base law, the step family `oracle`, and its descent laws `hooks`. -/
noncomputable def utv_framework_inst
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        UTVSimilarityOracle m n)
    (hooks : UTVDescentHooks oracle) :
    RectSubtypeInductionInstance ℂ :=
  mkRectSubtypeInductionInstanceFromStrategy
    UTV_P
    utv_base_univ
    (utv_strategy_data oracle hooks)

/-- A unitary step family `oracle` and its transport and lift laws `hooks` give
a complex UTV decomposition with an upper trapezoidal middle factor. -/
theorem exists_utv_framework
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        UTVSimilarityOracle m n)
    (hooks : UTVDescentHooks oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasUTV A := by
  have hP :
      (utv_framework_inst oracle hooks).P (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := utv_framework_inst oracle hooks) A
  exact hP

/-- A unitary step family `oracle` gives a complex UTV decomposition with an upper
trapezoidal middle factor via the standard transport and lift laws. -/
theorem exists_utv_framework_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        UTVSimilarityOracle m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasUTV A := by
  exact exists_utv_framework oracle (utv_descent_hooks oracle) A

/-- Construct the unitary UTV descent step for a nonempty finite ordered shape
from the SVD head-basis data. -/
noncomputable def utv_step_oracle
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    UTVSimilarityOracle m n :=
  utvSimilarityOracleOfSVDBlockReady m n
    (svdBlockReadyOracleOfHeadSingularVectorData m n
      (svdHeadSingularVectorDataOfHeadBasisData m n (svdHeadBasisData m n)))

/-- A finite ordered rectangular complex matrix admits a factorization `A = U * T * Vᴴ`
with unitary `U` and `V` and an upper trapezoidal `T`, via rectangular descent. -/
theorem exists_utv
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) :
    HasUTV A := by
  exact exists_utv_framework_oracle
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        utv_step_oracle (m := p) (n := q))
    A

end MatDecompFormal.Instances
