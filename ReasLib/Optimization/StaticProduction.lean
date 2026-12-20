/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Static production and geometric-mean efficiency

A static strategy has a positive output in each period. Its cumulative
output is the product of these outputs, and its average efficiency is
their geometric mean. Maximizing the product therefore attains the
supremum of average efficiency over feasible strategies.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 7.
-/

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

/-- A static strategy `xStatic` that maximizes cumulative output also maximizes
geometric-mean efficiency over the feasible subtype `P`. -/
theorem staticEfficiency_isMaxOn_of_totalOutput
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (xStatic : P)
    (hoptimal : IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic) :
    IsMaxOn (staticProductionAverageEfficiency ψ) Set.univ xStatic := by
  rw [isMaxOn_univ_iff] at hoptimal ⊢
  intro y
  rw [staticProductionAverageEfficiency_def, staticProductionAverageEfficiency_def]
  have hy_nonneg : 0 ≤ staticProductionTotalOutput ψ y := by
    rw [staticProductionTotalOutput_def]
    exact le_of_lt (Finset.prod_pos fun k _ ↦ (ψ k y).property)
  exact Real.rpow_le_rpow
    hy_nonneg
    (hoptimal y)
    (by positivity)

/-- A static strategy `xStatic` that maximizes cumulative output attains the supremum
of geometric-mean efficiencies over the feasible subtype `P`. -/
theorem staticProductionAverageEfficiency_eq_sSup_of_optimalStaticStrategy
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (xStatic : P)
    (hoptimal : IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic) :
    sSup (Set.range (staticProductionAverageEfficiency ψ)) =
      staticProductionAverageEfficiency ψ xStatic := by
  have hoptimalEfficiency :
      IsMaxOn (staticProductionAverageEfficiency ψ) Set.univ xStatic :=
    staticEfficiency_isMaxOn_of_totalOutput ψ xStatic
      hoptimal
  have hne : (Set.range (staticProductionAverageEfficiency ψ)).Nonempty :=
    ⟨_, xStatic, rfl⟩
  have hbdd : BddAbove (Set.range (staticProductionAverageEfficiency ψ)) := by
    refine ⟨staticProductionAverageEfficiency ψ xStatic, ?_⟩
    rintro y ⟨z, rfl⟩
    exact (isMaxOn_univ_iff.mp hoptimalEfficiency z)
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro y ⟨z, rfl⟩
    exact (isMaxOn_univ_iff.mp hoptimalEfficiency z)
  · exact le_csSup hbdd ⟨xStatic, rfl⟩
