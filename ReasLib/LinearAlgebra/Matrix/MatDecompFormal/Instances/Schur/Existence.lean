/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Schur.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Schur.Spectral

/-!
# Algebraic and unitary Schur triangularization

Finite square matrices over an algebraically closed field admit triangularization
by invertible similarity, and complex square matrices admit triangularization by
unitary similarity. Both constructions use square-matrix induction, reducing
to a smaller trailing block after a one-step similarity.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- The square induction base criterion forces dimension zero, where algebraic
Schur triangularization holds over any field. -/
theorem schur_base_univ
    {K : Type u} [Field K] (x : SquareUniverse K) :
    ((∀ (x_sub : PosSquareUniverse K), (x_sub : SquareUniverse K) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      Schur_P x := by
  intro hx
  exact base_schur_zero_dim_sq
    (squareSubtypeBaseDimEqZero x hx)

/-- Assemble the square descent strategy for algebraic Schur triangularization
over a field `K` from a family of invertible-similarity step oracles and the
associated law for lifting a trailing-block witness. -/
noncomputable def schur_strategy_data
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι)
    (hooks : SchurDescentHooks K oracle) :
    SquareStrategyData K Schur_P :=
  mkSquareStrategyData
    (schur_strategy_core K oracle)
    (schur_strategy_proof K oracle hooks)

/-- Assemble the square induction object for algebraic Schur triangularization
over a field `K`, combining the zero-dimensional base case with the descent
strategy from the given invertible-similarity oracles and lift law. -/
noncomputable def schur_framework_inst
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι)
    (hooks : SchurDescentHooks K oracle) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstanceFromStrategy
    Schur_P
    schur_base_univ
    (schur_strategy_data K oracle hooks)

/--
Over a field, a one-step invertible-similarity oracle on all nonempty finite
ordered index types and its associated lift law suffice to triangularize any
finite ordered square matrix by invertible similarity. Square induction
transports the lifted witness back through the one-step similarity.
-/
theorem exists_schur_framework
    {K : Type u} [Field K]
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        SchurStepOracle K κ)
    (hooks : SchurDescentHooks K oracle)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasSchur A := by
  have hP :
      (schur_framework_inst K oracle hooks).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := schur_framework_inst K oracle hooks) A
  exact hP

/--
Over a field, a one-step invertible-similarity oracle on all nonempty finite
ordered index types suffices to triangularize any finite ordered square matrix
by invertible similarity. The descent hooks are constructed from the supplied
oracle by extending the trailing-block witness across the leading block.
-/
theorem exists_schur_framework_oracle
    {K : Type u} [Field K]
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        SchurStepOracle K κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasSchur A := by
  exact exists_schur_framework oracle (schur_descent_hooks K oracle) A

/--
Every finite ordered square matrix over an algebraically closed field is
similar to an upper triangular matrix via an invertible matrix. Square descent
uses the one-step similarity supplied by algebraic closure.
-/
theorem exists_schur
    {K : Type u} [Field K] [IsAlgClosed K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasSchur A := by
  exact exists_schur_framework_oracle
    (schur_step_oracle_of_isAlgClosed K) A

/-- The square induction base criterion forces dimension zero, where complex
unitary Schur triangularization holds. -/
theorem unitarySchur_base_univ (x : SquareUniverse ℂ) :
    ((∀ (x_sub : PosSquareUniverse ℂ), (x_sub : SquareUniverse ℂ) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      UnitarySchur_P x := by
  intro hx
  exact base_unitarySchur_zero_dim_sq
    (squareSubtypeBaseDimEqZero x hx)

/-- Assemble the square descent strategy for complex unitary Schur
triangularization from a family of unitary-similarity step oracles and the
associated law for lifting a trailing-block witness. -/
noncomputable def unitary_schur_strategy_data
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι)
    (hooks : UnitarySchurDescentHooks oracle) :
    SquareStrategyData ℂ UnitarySchur_P :=
  mkSquareStrategyData
    (unitary_schur_strategy_core oracle)
    (unitary_schur_strategy_proof oracle hooks)

/-- Assemble the square induction object for complex unitary Schur
triangularization, combining the zero-dimensional base case with the descent
strategy from the given unitary-similarity oracles and lift law. -/
noncomputable def unitary_schur_framework_inst
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι)
    (hooks : UnitarySchurDescentHooks oracle) :
    SquareSubtypeInductionInstance ℂ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    UnitarySchur_P
    unitarySchur_base_univ
    (unitary_schur_strategy_data oracle hooks)

/--
A one-step unitary-similarity oracle on all nonempty finite ordered index types
and its associated lift law suffice to triangularize any finite ordered complex
square matrix by unitary similarity. The oracle zeros the lower-left block,
and square induction uses the lift law to extend the trailing-block witness.
-/
theorem exists_unitary_schur_framework
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        UnitarySchurStepOracle κ)
    (hooks : UnitarySchurDescentHooks oracle)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitarySchur A := by
  have hP :
      (unitary_schur_framework_inst oracle hooks).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := unitary_schur_framework_inst oracle hooks) A
  exact hP

/--
A one-step unitary-similarity oracle on all nonempty finite ordered index types
suffices to triangularize any finite ordered complex square matrix by unitary
similarity. The descent hooks are constructed from the supplied oracle by
extending the trailing-block witness with a unitary block diagonal similarity.
-/
theorem exists_unitary_schur_of_oracle
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        UnitarySchurStepOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitarySchur A := by
  exact exists_unitary_schur_framework
    oracle (unitary_schur_descent_hooks oracle) A

/--
Every finite ordered complex square matrix is unitarily similar to an upper
triangular matrix. The one-step unitary similarity makes the lower-left block
vanish by normalizing an eigenvector and extending it to an orthonormal basis.
-/
theorem exists_unitary_schur
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitarySchur A := by
  exact exists_unitary_schur_of_oracle unitarySchurStepOracle A

end MatDecompFormal.Instances
