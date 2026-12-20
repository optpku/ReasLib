/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Tridiagonalization.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Existence

/-!
# Unitary tridiagonalization by descent

Strict square descent combines a dimension-zero base case with oracle-supplied
unitary steps and certified lifts from the tail to the parent matrix.
A separate route uses boundary-column descent for unitary Hessenberg reduction,
then converts Hermitian upper Hessenberg form to tridiagonal form.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- The square-descent base condition forces dimension zero, where a Hermitian
matrix admits a unitary tridiagonalization. -/
theorem tridiagonalization_base_univ (x : SquareUniverse ℂ) :
    ((∀ (x_sub : PosSquareUniverse ℂ), (x_sub : SquareUniverse ℂ) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      Tridiagonalization_P x := by
  intro hx hHerm
  have hzero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  have hEmpty : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp hzero
  have hsub : Subsingleton x.ι := ⟨fun i _ => (hEmpty.false i).elim⟩
  exact @base_unitaryTridiagonalization_subsingleton _ _ _ _ hsub x.A hHerm

/-- The square-descent strategy for unitary tridiagonalization, with transport
and lift laws supplied by the unitary similarity oracle family. -/
noncomputable def tridiagonalization_strategy_data
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        TridiagonalizationSimilarityOracle ι) :
    SquareStrategyData ℂ Tridiagonalization_P :=
  mkSquareStrategyData
    (tridiagonalization_strategy_core oracle)
    (tridiagonalization_strategy_proof oracle)

/-- The square-subtype induction driver for unitary tridiagonalization,
combining the dimension-zero base case with the oracle-driven strategy. -/
noncomputable def tridiagonalization_framework_inst
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        TridiagonalizationSimilarityOracle ι) :
    SquareSubtypeInductionInstance ℂ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    Tridiagonalization_P
    tridiagonalization_base_univ
    (tridiagonalization_strategy_data oracle)

/--
Framework-routed unitary tridiagonalization theorem conditional on a one-step
unitary similarity oracle.
-/
theorem exists_unitary_tridiagonalization_framework
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        TridiagonalizationSimilarityOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A := by
  have hP :
      (tridiagonalization_framework_inst oracle).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := tridiagonalization_framework_inst oracle) A
  exact hP hA

/--
A finite Hermitian matrix admits a unitary tridiagonalization when the step
oracle supplies a unitary similarity together with a certified lift from a
tridiagonalization of the tail to one of the parent matrix.
-/
theorem exists_unitary_tridiagonalization_framework_stepOracle
    (stepOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        TridiagonalizationStepOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A := by
  let oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        TridiagonalizationSimilarityOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      tridiagonalizationSimilarityOracleOfStepOracle κ (stepOracle (κ := κ))
  exact exists_unitary_tridiagonalization_framework oracle A hA

/--
Framework theorem stated in terms of the concrete head-tail block readiness
oracle.  The separate `blockLift` argument is the local block algebra showing
that the explicit first-column readiness lifts a tail tridiagonalization to the
parent problem.
-/
theorem exists_unitary_tridiagonalization_framework_blockReadyOracle
    (blockLift :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        TridiagonalizationBlockLiftTheorem κ)
    (blockOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        TridiagonalizationBlockReadyOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A := by
  let stepOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        TridiagonalizationStepOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      tridiagonalizationStepOracleOfBlockReadyOracle κ
        (blockLift (κ := κ)) (blockOracle (κ := κ))
  exact exists_unitary_tridiagonalization_framework_stepOracle stepOracle A hA

/--
Hermitian tridiagonalization obtained from the unitary Hessenberg descent.

This theorem is still framework-routed: the Hessenberg reduction is produced by
the boundary-column descent driver, and Hermitian upper Hessenberg form is then
converted to tridiagonal form.
-/
theorem exists_unitary_tridiagonalization_of_unitaryHessenbergOracle
    (oracle : UnitaryHessenbergBoundaryStepOracle.{u})
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A :=
  hasUnitaryTridiagonalization_of_hasUnitaryHessenberg hA
    (exists_unitary_hessenberg_reduction oracle A)

end MatDecompFormal.Instances
