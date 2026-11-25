/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Defs

@[expose] public section

open scoped BigOperators

noncomputable section

universe u

variable {X : Type u}

/-- The cumulative production of a static strategy `x` is the product of its positive outputs
`ψ k x` over the periods `0, ..., N`. -/
def staticProductionTotalOutput
    {P : Set X} {N : ℕ} (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : P) : ℝ :=
  ∏ k : Fin (N + 1), (ψ k x : ℝ)

/-- The cumulative production of `x` is the period-by-period product `∏_{k=0}^N ψ_k(x)`. -/
theorem staticProductionTotalOutput_def
    {P : Set X} {N : ℕ} (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : P) :
    staticProductionTotalOutput ψ x = ∏ k : Fin (N + 1), (ψ k x : ℝ) :=
  rfl

/-- The geometric-mean efficiency of a static strategy `x` over the periods `0, ..., N` is its
cumulative production raised to the real power `1 / (N + 1)`. -/
def staticProductionAverageEfficiency
    {P : Set X} {N : ℕ} (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : P) : ℝ :=
  Real.rpow (staticProductionTotalOutput ψ x) ((1 : ℝ) / (N + 1 : ℝ))

/-- The average efficiency of `x` is the geometric mean of its period outputs, given by the
real power of its cumulative production with exponent `1 / (N + 1)`. -/
theorem staticProductionAverageEfficiency_def
    {P : Set X} {N : ℕ} (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : P) :
    staticProductionAverageEfficiency ψ x =
      Real.rpow (staticProductionTotalOutput ψ x) ((1 : ℝ) / (N + 1 : ℝ)) :=
  rfl
