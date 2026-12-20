/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Portfolio returns and constant-share benchmarks

The return in each period is the dot product of the price relatives and the
simplex weights for that period. Their product is cumulative return, and their
geometric mean is average growth. The module defines the optimal constant-share
portfolios over a feasible set and shows that any such maximizer attains both
the optimal cumulative return and the corresponding average growth rate.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

@[expose] public section

open scoped BigOperators
open Matrix

noncomputable section

namespace Portfolio

variable {n N : ℕ}

/-- The cumulative return of a feasible portfolio trace `x` over periods `0, ..., N`,
using the price relatives `c` at each period. -/
def cumulativeReturn
    {P : Set (standardSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : Fin (N + 1) → P) : NNReal :=
  ∏ k : Fin (N + 1), c k ⬝ᵥ (x k).val.val

/-- The cumulative return is the product of the period returns
`∏_{k=0}^N ⟪c_k, x_k⟫`. -/
@[simp] theorem cumulativeReturn_eq_prod
    {P : Set (standardSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : Fin (N + 1) → P) :
    cumulativeReturn c x =
      ∏ k : Fin (N + 1), c k ⬝ᵥ (x k).val.val :=
  rfl

/-- The average growth rate of a feasible portfolio trace `x` over periods `0, ..., N`
is the geometric mean of its period returns `⟪c_k, x_k⟫`. -/
def averageGrowthRate
    {P : Set (standardSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : Fin (N + 1) → P) : NNReal :=
  cumulativeReturn c x ^ ((1 : ℝ) / (N + 1))

/-- The average growth rate is the cumulative return raised to the real power
`1 / (N + 1)`. -/
@[simp] theorem averageGrowthRate_eq_rpow
    {P : Set (standardSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : Fin (N + 1) → P) :
    averageGrowthRate c x =
      cumulativeReturn c x ^ ((1 : ℝ) / (N + 1)) :=
  rfl

/-- The average growth rate over periods `0, ..., N` is the product of the dot products
of the price relatives and portfolio weights, raised to the real power `1 / (N + 1)`. -/
theorem averageGrowthRate_eq_prod_rpow
    {P : Set (standardSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : Fin (N + 1) → P) :
    averageGrowthRate c x =
      (∏ k : Fin (N + 1), c k ⬝ᵥ (x k).val.val) ^ ((1 : ℝ) / (N + 1)) := by
  rw [averageGrowthRate_eq_rpow, cumulativeReturn_eq_prod]

/-- The cumulative return of a constant-share portfolio uses the same simplex weights
`x` in each period `0, ..., N`. -/
def constantShareReturn
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : standardSimplex NNReal (Fin n)) : NNReal :=
  cumulativeReturn (P := Set.univ) c (fun _ => ⟨x, Set.mem_univ x⟩)

/-- The constant-share return is the product of the period returns
`∏_{k=0}^N ⟪c_k, x⟫`. -/
@[simp] theorem constantShareReturn_eq_prod
    (c : Fin (N + 1) → Fin n → NNReal)
    (x : standardSimplex NNReal (Fin n)) :
    constantShareReturn c x = ∏ k : Fin (N + 1), c k ⬝ᵥ x.1 :=
  rfl

/-- The set of optimal constant-share portfolios consists of the feasible weights in `P`
that maximize the cumulative return `x ↦ ∏_{k=0}^N ⟪c_k, x⟫`. -/
def constantShareArgmax
    (P : Set (standardSimplex NNReal (Fin n)))
    (c : Fin (N + 1) → Fin n → NNReal) : Set (standardSimplex NNReal (Fin n)) :=
  {x | x ∈ P ∧ IsMaxOn (constantShareReturn c) P x}

/-- Membership in the constant-share argmax means feasibility in `P` and maximality
of the cumulative return on `P`. -/
@[simp] theorem mem_constantShareArgmax_iff
    {P : Set (standardSimplex NNReal (Fin n))}
    {c : Fin (N + 1) → Fin n → NNReal}
    {x : standardSimplex NNReal (Fin n)} :
    x ∈ constantShareArgmax P c ↔ x ∈ P ∧ IsMaxOn (constantShareReturn c) P x :=
  Iff.rfl

/-- The optimal cumulative return is the supremum of the constant-share returns over
the feasible set `P`. -/
def optimalConstantShareReturn
    (P : Set (standardSimplex NNReal (Fin n)))
    (c : Fin (N + 1) → Fin n → NNReal) : NNReal :=
  sSup (constantShareReturn c '' P)

/-- The optimal constant-share return is the supremum of the image of `P` under
the cumulative-return objective. -/
@[simp] theorem optimalConstantShareReturn_eq_sSup
    (P : Set (standardSimplex NNReal (Fin n)))
    (c : Fin (N + 1) → Fin n → NNReal) :
    optimalConstantShareReturn P c = sSup (constantShareReturn c '' P) :=
  rfl

/-- Any feasible maximizer `xStar` of the constant-share return attains the supremum
of returns over `P`. -/
theorem optimalConstantShareReturn_eq_of_mem_argmax
    {P : Set (standardSimplex NNReal (Fin n))}
    {c : Fin (N + 1) → Fin n → NNReal}
    {xStar : standardSimplex NNReal (Fin n)}
    (hxStar : xStar ∈ constantShareArgmax P c) :
    optimalConstantShareReturn P c = constantShareReturn c xStar := by
  rcases mem_constantShareArgmax_iff.mp hxStar with ⟨hxP, hmax⟩
  have hLUB : IsLUB (constantShareReturn c '' P) (constantShareReturn c xStar) :=
    IsMaxOn.isLUB hxP hmax
  rw [optimalConstantShareReturn_eq_sSup]
  exact hLUB.csSup_eq ⟨constantShareReturn c xStar, Set.mem_image_of_mem _ hxP⟩

/-- The optimal average growth rate of a constant-share portfolio is the `(N + 1)`-st
root of the optimal cumulative return. -/
def optimalConstantShareGrowthRate
    (P : Set (standardSimplex NNReal (Fin n)))
    (c : Fin (N + 1) → Fin n → NNReal) : NNReal :=
  optimalConstantShareReturn P c ^ ((1 : ℝ) / (N + 1 : ℝ))

/-- The optimal average growth rate is the optimal constant-share return raised
to the real power `1 / (N + 1)`. -/
@[simp] theorem optimalConstantShareGrowthRate_eq_rpow
    (P : Set (standardSimplex NNReal (Fin n)))
    (c : Fin (N + 1) → Fin n → NNReal) :
    optimalConstantShareGrowthRate P c =
      optimalConstantShareReturn P c ^ ((1 : ℝ) / (N + 1 : ℝ)) :=
  rfl

/-- At any optimal constant-share portfolio `xStar`, the geometric mean of its period
returns equals the optimal average growth rate. -/
theorem optimalConstantShareGrowthRate_eq_of_mem_argmax
    {P : Set (standardSimplex NNReal (Fin n))}
    {c : Fin (N + 1) → Fin n → NNReal}
    {xStar : standardSimplex NNReal (Fin n)}
    (hxStar : xStar ∈ constantShareArgmax P c) :
    optimalConstantShareGrowthRate P c =
      constantShareReturn c xStar ^ ((1 : ℝ) / (N + 1 : ℝ)) := by
  rw [optimalConstantShareGrowthRate_eq_rpow, optimalConstantShareReturn_eq_of_mem_argmax hxStar]

end Portfolio
