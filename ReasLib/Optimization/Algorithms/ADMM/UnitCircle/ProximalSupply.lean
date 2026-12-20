/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.CausalSupply
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagSupplyInner
import ReasLib.Optimization.Proximal.GraphInterpolation

/-!
# Nonnegative supply along the discounted proximal homotopy

For square-summable input, scaling the discounted proximal map by a factor
in `[0, 1]` produces block signals satisfying a convex graph inequality.
When the objectives admit zero as a subgradient at the origin and each
discount correction is bounded by half the supply weight, this inequality
gives a nonnegative paired supply for the bilateral lag operators.
-/

public section

open scoped BigOperators ENNReal

namespace ADMM.UnitCircle.Causal

/-- The paired supply of the scaled discounted proximal family is nonnegative
for `0 ≤ τ ≤ 1` when each closed proper convex objective has zero subgradient at
zero, the discount is positive, and the block corrections satisfy the lag-weight
bound. The convex graph inequality supplies the sign for the bilateral lag
operators used in Parseval separation. -/
theorem pairedSupply_discountedProx_nonneg {m ℓ : ℕ} (c : LagWeights ℓ)
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0) {α : ℝ} (hα : 0 < α)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (hcorrection : ∀ b, |Supply.discountCorrection c b α| ≤ c.omega / 2) :
    0 ≤ pairedSupply c α v (τ • discountedProx hφ α v) hv
      ((discountedProx_memℓp hφ hzero hα v hv).const_smul τ) := by
  let y := τ • discountedProx hφ α v
  have hy : Memℓp y 2 := (discountedProx_memℓp hφ hzero hα v hv).const_smul τ
  unfold pairedSupply
  apply Finset.sum_nonneg
  intro b _
  let X := proximalHomotopyPoint hφ α τ v b
  let G := proximalHomotopyResidual hφ α τ v b
  have hx := squareSummable_of_discount_eq α y hy b X
    (proximalHomotopyPoint_discount hφ α τ v b)
  have hg := squareSummable_of_discount_eq α (v - y) (hv.sub hy) b G
    (proximalHomotopyResidual_discount hφ hα τ v b)
  have hdata : Supply.GraphData X G :=
    (_root_.ADMM.UnitCircle.Supply.GraphData.ofScaledProximal
      (hφ b) (hzero b) (undiscountedProxInput α v b) τ hτ0 hτ1).scale α
  have hs := Supply.discounted_supply_of_graphData c b hdata hx hg (hcorrection b)
  have hsign := hs.1.trans hs.2
  have hi := congrArg Complex.re (Supply.weighted_blockSupply_inner c b α X G hx hg)
  simp only [Complex.ofReal_re, Complex.re_sum] at hi
  rw [hi] at hsign
  simp only [complexLp_of_discount_eq α y hy b X (proximalHomotopyPoint_discount hφ α τ v b),
    complexLp_of_discount_eq α (v - y) (hv.sub hy) b G
      (proximalHomotopyResidual_discount hφ hα τ v b)] at hsign
  refine hsign.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateLp_sub v y hv hy b a]

end ADMM.UnitCircle.Causal
