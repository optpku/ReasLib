/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Coordinate
public import ReasLib.Optimization.Problems.ADMM.SubgradientGraph
public import ReasLib.Optimization.Problems.ADMM.SubgradientInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subgradient interpolation data from scaled proximal points

Suppose the origin minimizes a closed proper convex objective. Given proximal
points `xₖ` at centers `zₖ` and a scale `τ ∈ [0, 1]`, the construction uses
sample points `τ • xₖ` and subgradient candidates `zₖ - τ • xₖ`. The assigned
heights are the centered objective values at `xₖ` multiplied by `τ`, plus
the correction `τ (1 - τ) ‖xₖ‖² / 2`. These data satisfy the convex
support inequalities between samples and the bounds from the origin.
-/

@[expose] public section

namespace ADMM

/-- The objective value at the proximal point with center `z`, minus the value at
the origin, using the totalized conversion `EReal.toReal` for both values. When zero
is a subgradient at the origin, the subtracted value is the objective minimum,
so centering absorbs any additive constant. -/
noncomputable def proximalGraphValue {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin m → ℝ) : ℝ :=
  UnitCircle.Supply.graphValue φ (proximalMap hφ z)

namespace UnitCircle.Supply

open ADMM.ConvergenceProof (subgradient_support_real)

/-- For an objective with zero subgradient at the origin and a scale
`0 ≤ τ ≤ 1`, scaling each proximal point `x` to `τ • x` and taking the
normal to be the center minus `τ • x` gives convex graph interpolation data.
The height is the scaled centered proximal value plus the explicit nonnegative
quadratic correction `τ * (1 - τ) / 2 * dotProduct x x`, including at `τ = 0`. -/
noncomputable def GraphData.ofScaledProximal {m : ℕ}
    {φ : (Fin m → ℝ) → EReal} (hφ : IsClosedProperConvex φ)
    (hzero : IsSubgradientAt φ 0 0) (z : ℕ → Fin m → ℝ)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    GraphData (fun k ↦ τ • proximalMap hφ (z k))
      (fun k ↦ z k - τ • proximalMap hφ (z k)) where
  value k := τ * proximalGraphValue hφ (z k) +
    τ * (1 - τ) / 2 * dotProduct (proximalMap hφ (z k)) (proximalMap hφ (z k))
  nonneg k := by
    have hp : 0 ≤ proximalGraphValue hφ (z k) :=
      (graphValue_bounds hzero (proximalMap_subgradient hφ (z k))).1
    have hq : 0 ≤ dotProduct (proximalMap hφ (z k)) (proximalMap hφ (z k)) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    exact add_nonneg (mul_nonneg hτ0 hp)
      (mul_nonneg (div_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hτ1)) (by norm_num)) hq)
  origin_upper k := by
    let x := proximalMap hφ (z k)
    have hb : proximalGraphValue hφ (z k) ≤ dotProduct (z k - x) x :=
      (graphValue_bounds hzero (proximalMap_subgradient hφ (z k))).2
    have hbτ := mul_le_mul_of_nonneg_left hb hτ0
    have hq : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hcoef : 0 ≤ τ * (1 - τ) := mul_nonneg hτ0 (sub_nonneg.mpr hτ1)
    have hdefect := mul_nonneg hcoef hq
    change τ * proximalGraphValue hφ (z k) + τ * (1 - τ) / 2 * dotProduct x x ≤
      dotProduct (z k - τ • x) (τ • x)
    simp only [sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hbτ ⊢
    nlinarith only [hbτ, hdefect]
  support i j := by
    let x := proximalMap hφ (z i)
    let y := proximalMap hφ (z j)
    have h := subgradient_support_real (proximalMap_subgradient hφ (z i))
      (proximalMap_subgradient hφ (z j))
    have hb : proximalGraphValue hφ (z i) - proximalGraphValue hφ (z j) ≤
        dotProduct (z i - x) (x - y) := by
      dsimp only [proximalGraphValue, graphValue, x, y]
      simp only [dotProduct_sub] at h ⊢
      linarith only [h]
    have hbτ := mul_le_mul_of_nonneg_left hb hτ0
    have hq : 0 ≤ dotProduct (x - y) (x - y) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hcoef : 0 ≤ τ * (1 - τ) / 2 :=
      div_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hτ1)) (by norm_num)
    have hdefect := mul_nonneg hcoef hq
    change (τ * proximalGraphValue hφ (z i) + τ * (1 - τ) / 2 * dotProduct x x) -
        (τ * proximalGraphValue hφ (z j) + τ * (1 - τ) / 2 * dotProduct y y) ≤
      dotProduct (z i - τ • x) (τ • x - τ • y)
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at hbτ hdefect ⊢
    rw [dotProduct_comm y x] at hdefect
    nlinarith only [hbτ, hdefect]

/-- The height at sample `k` is its scaled centered proximal value plus the
quadratic correction for the squared length of the original proximal point. -/
theorem GraphData.ofScaledProximal_value {m : ℕ}
    {φ : (Fin m → ℝ) → EReal} (hφ : IsClosedProperConvex φ)
    (hzero : IsSubgradientAt φ 0 0) (z : ℕ → Fin m → ℝ)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (k : ℕ) :
    (GraphData.ofScaledProximal hφ hzero z τ hτ0 hτ1).value k =
      τ * proximalGraphValue hφ (z k) +
        τ * (1 - τ) / 2 * dotProduct (proximalMap hφ (z k)) (proximalMap hφ (z k)) :=
  rfl

end UnitCircle.Supply

end ADMM
