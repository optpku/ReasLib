/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Hessenberg.Direct

/-!
# Upper Hessenberg reduction by square-matrix induction

Square-subtype induction combines the dimension-zero base case with descent on the tail
of a conjugated matrix. Families of one-step similarity oracles or step oracles supply
the inverse pairs and block-lift readiness needed for reduction over a semiring.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- If a square matrix lies outside the positive square subtype or its measure is at most
the base measure, its index type has cardinality zero and it admits Hessenberg reduction. -/
theorem hessenberg_base_univ {R : Type u} [Semiring R] (x : SquareUniverse R) :
    ((∀ (x_sub : PosSquareUniverse R), (x_sub : SquareUniverse R) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      Hessenberg_P x := by
  intro hx
  have hzero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  have hcard : Fintype.card x.ι ≤ 1 := hzero.le.trans (Nat.zero_le 1)
  have hsub : Subsingleton x.ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact @base_hessenberg_subsingleton _ _ _ _ _ _ hsub x.A

/-- A similarity oracle family determines a square-matrix strategy that conjugates each
nonempty matrix, passes to its tail slice, and supplies the transport and block-lift laws
for Hessenberg reduction. -/
noncomputable def hessenberg_strategy_data
    {R : Type u} [Semiring R]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        HessenbergSimilarityOracle R ι) :
    SquareStrategyData R Hessenberg_P :=
  mkSquareStrategyData
    (hessenberg_strategy_core oracle)
    (hessenberg_strategy_proof oracle)

/-- The explicit square-subtype induction record for Hessenberg reduction, assembled
from the cardinality-zero base case and the strategy determined by the similarity oracle family. -/
noncomputable def hessenberg_framework_inst
    {R : Type u} [Semiring R]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        HessenbergSimilarityOracle R ι) :
    SquareSubtypeInductionInstance R :=
  mkSquareSubtypeInductionInstanceFromStrategy
    Hessenberg_P
    hessenberg_base_univ
    (hessenberg_strategy_data oracle)

/-- A family of similarity oracles on nonempty finite ordered index types gives an upper
Hessenberg matrix similar to any square matrix over the semiring, including one with
empty index type. The oracles supply one-step conjugations and descent readiness for
square-subtype induction. -/
theorem exists_hessenberg_reduction_framework
    {R : Type u} [Semiring R]
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        HessenbergSimilarityOracle R κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R) :
    HasHessenberg A := by
  have hP :
      (hessenberg_framework_inst oracle).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := hessenberg_framework_inst oracle) A
  exact hP

/-- A family of step oracles on nonempty finite ordered index types gives an upper
Hessenberg matrix similar to any square matrix over the semiring, including one with
empty index type. Each step oracle's inverse pair and lift-readiness law supply the
corresponding similarity oracle. -/
theorem exists_hessenberg_reduction_framework_stepOracle
    {R : Type u} [Semiring R]
    (stepOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        HessenbergStepOracle R κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R) :
    HasHessenberg A := by
  let oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        HessenbergSimilarityOracle R κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      hessenbergSimilarityOracleOfStepOracle R κ (stepOracle (κ := κ))
  exact exists_hessenberg_reduction_framework oracle A

end MatDecompFormal.Instances
