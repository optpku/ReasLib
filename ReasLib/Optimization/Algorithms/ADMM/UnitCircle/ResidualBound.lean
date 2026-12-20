/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Initialization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.AuxiliarySupply
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.DiscountedCoercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Initialized residual and merit bounds

A spectral lower bound for the discounted supply controls an auxiliary history
whose supply and residual agree with the actual ones after a finite prefix.
The prefix contributes a discount-independent bound on the actual weighted
supply plus residual energy. Subgradient inequalities then bound the residual
energy alone and also together with the origin merit.

If the shifted histories are square summable for discounts sufficiently close
to one, the uniform bound implies summability of the undiscounted squared
forward differences of the multiplier.
-/

public section

open ADMM.ConvergenceProof (coordinateSquare coordinateSquare_nonneg)
open Filter
open scoped BigOperators ComplexOrder Topology

namespace ADMM.UnitCircle.Initialized

open Supply Fourier

/-- The initialized ADMM residual energy, weighted by the discount and scaled by the residual
coefficient, is bounded by a fixed finite prefix correction independent of the discount.
The estimate assumes a spectral supply bound on the unit circle, subgradient graph membership
at the origin and along the actual histories, discounted square summability of the shifted
histories, and a bound on each block’s discount correction. -/
theorem initialized_residual_bound {m ℓ : ℕ} (c : LagWeights ℓ)
    {α γ c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 ≤ c₀)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 →
      (supplySymbol c α γ z -
        ((c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (η w : ℕ → Fin m → ℝ) (φ : Fin 2 → (Fin m → ℝ) → EReal)
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (φ b) (actualNormal γ η w b k) (actualPoint η w b k))
    (hη : SquareSummable α (fun k ↦ η (k + 1)))
    (hw : SquareSummable α (fun k ↦ w (k + 1)))
    (hcorrection : ∀ b, |discountCorrection c b α| ≤ c.omega / 2) :
    c.epsilon * (∑' k, timeWeight α k * coordinateSquare (actualResidual w k)) ≤
      initializationError c γ η w := by
  let η' := fun k ↦ η (k + 1)
  let w' := fun k ↦ w (k + 1)
  have hpx (b : Fin 2) : SquareSummable α (actualPoint η w b) :=
    (auxPoint_summable hη hw b).of_eq_after_zero
      (fun k hk ↦ (auxPoint_eq_actual_after_zero η w b k hk).symm)
  have hng (b : Fin 2) : SquareSummable α (actualNormal γ η w b) :=
    (auxNormal_summable hη hw γ b).of_eq_after_zero
      (fun k hk ↦ (auxNormal_eq_actual_after_zero γ η w b k hk).symm)
  have hactual := summable_totalSupply c α (actualPoint η w) (actualNormal γ η w) hpx hng
  have haux := summable_totalSupply c α (auxPoint η' w') (auxNormal γ η' w')
    (auxPoint_summable hη hw) (auxNormal_summable hη hw γ)
  have hresaux := auxResidual_summable hw
  have hres := weighted_actualResidual_summable w hw
  have hactualpos : 0 ≤ ∑' k, timeWeight α k * actualSupply c γ η w k := by
    change 0 ≤ ∑' k, timeWeight α k *
      (∑ b : Fin 2, blockSupply c b (actualPoint η w b) (actualNormal γ η w b) k)
    rw [tsum_totalSupply c α _ _ hpx hng]
    apply Finset.sum_nonneg
    intro b _
    have hb := discounted_convex_supply c b (hzero b) (hgraph b) (hpx b) (hng b) (hcorrection b)
    exact hb.1.trans hb.2
  have hauxbound : (∑' k, timeWeight α k * auxSupply c γ η w k) +
      c.epsilon * (∑' k, timeWeight α k * coordinateSquare (auxResidual w' k)) ≤ 0 := by
    change (∑' k, timeWeight α k * (∑ b : Fin 2,
      blockSupply c b (auxPoint η' w' b) (auxNormal γ η' w' b) k)) + _ ≤ 0
    rw [tsum_totalSupply c α _ _ (auxPoint_summable hη hw) (auxNormal_summable hη hw γ)]
    exact auxiliary_supply_nonpositive c hα1 hc₀ hQ η' w' hη hw
  exact residual_bound_of_prefix_corrections hα0 hα1 hactual haux hres hresaux
    c.epsilon_pos.le hactualpos hauxbound (ℓ + 1)
    (auxSupply_eq_actual_after_prefix c γ η w)
    (fun k hk ↦ congrArg coordinateSquare (auxResidual_eq_actual_after_zero w k hk))

/-- If both shifted histories are discounted square summable for discounts sufficiently
close to one from below, then the actual squared forward differences of the multiplier
are summable without a discount. The estimate assumes positive parameters, balanced
lag moments, unit-circle coercivity, and subgradient membership at zero and along the
actual histories of both blocks. -/
theorem residual_summable_of_discounted_state {m ℓ : ℕ} (c : LagWeights ℓ)
    {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ)
    (hbalance : BalancedMoments c) (hcircle : HasCoercivityBound c γ κ)
    (η w : ℕ → Fin m → ℝ) (φ : Fin 2 → (Fin m → ℝ) → EReal)
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (φ b) (actualNormal γ η w b k) (actualPoint η w b k))
    (hstate : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ),
      SquareSummable α (fun k ↦ η (k + 1)) ∧
      SquareSummable α (fun k ↦ w (k + 1))) :
    Summable (fun k ↦ coordinateSquare (w (k + 1) - w k)) := by
  obtain ⟨c₀, δ, hc₀, hδ, hQ⟩ :=
    supplySymbol_discounted_coercivity c hγ hκ hbalance hcircle
  have hα0 : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ), 0 < α :=
    (show ∀ᶠ α : ℝ in 𝓝 (1 : ℝ), 0 < α from lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hα1 : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ), α < 1 := self_mem_nhdsWithin
  have hclose : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ), 1 - δ < α :=
    (show ∀ᶠ α : ℝ in 𝓝 (1 : ℝ), 1 - δ < α from lt_mem_nhds (show 1 - δ < (1 : ℝ) by linarith)).filter_mono
      nhdsWithin_le_nhds
  have hcorr := (eventually_discountCorrection_small c).filter_mono
    (show 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
  have hbound : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ),
      Summable (fun k ↦ α ^ (2 * k) * (c.epsilon * coordinateSquare (actualResidual w k))) ∧
        (∑' k, α ^ (2 * k) * (c.epsilon * coordinateSquare (actualResidual w k))) ≤
          initializationError c γ η w := by
    filter_upwards [hstate, hα0, hα1, hclose, hcorr] with α hs ha0 ha1 hac hco
    have hr := weighted_actualResidual_summable w hs.2
    have ht := initialized_residual_bound c ha0.le ha1.le hc₀.le (hQ α hac ha1)
      η w φ hzero hgraph hs.1 hs.2 hco
    constructor
    · apply (hr.mul_left c.epsilon).congr
      intro k
      dsimp only [timeWeight]
      ring
    · calc
        _ = c.epsilon * (∑' k, timeWeight α k * coordinateSquare (actualResidual w k)) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro k
          dsimp only [timeWeight]
          ring
        _ ≤ _ := ht
  have hr := (remove_time_discount
    (fun k ↦ mul_nonneg c.epsilon_pos.le (coordinateSquare_nonneg (actualResidual w k))) hbound).1
  have hscaled := hr.mul_left c.epsilon⁻¹
  simpa only [actualResidual, fwdDiff, ← mul_assoc, inv_mul_cancel₀ c.epsilon_pos.ne', one_mul]
    using hscaled

/-- For a discount in `[0, 1]`, a unit-circle spectral supply bound and discounted square
summability of the shifted histories bound the full signed actual supply plus scaled residual
energy by the discount-independent finite prefix correction. -/
theorem initialized_supply_residual_bound {m ℓ : ℕ} (c : LagWeights ℓ)
    {α γ c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 ≤ c₀)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 →
      (supplySymbol c α γ z -
        ((c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (η w : ℕ → Fin m → ℝ)
    (hη : SquareSummable α (fun k ↦ η (k + 1)))
    (hw : SquareSummable α (fun k ↦ w (k + 1))) :
    (∑' k, timeWeight α k * actualSupply c γ η w k) +
      c.epsilon * (∑' k, timeWeight α k * coordinateSquare (actualResidual w k)) ≤
        initializationError c γ η w := by
  let η' := fun k ↦ η (k + 1)
  let w' := fun k ↦ w (k + 1)
  have hs := summable_totalSupply c α (actualPoint η w) (actualNormal γ η w)
    (actualPoint_squareSummable η w hη hw) (actualNormal_squareSummable γ η w hη hw)
  have hbs := summable_totalSupply c α (auxPoint η' w') (auxNormal γ η' w')
    (auxPoint_summable hη hw) (auxNormal_summable hη hw γ)
  have hr := weighted_actualResidual_summable w hw
  have hbr := auxResidual_summable hw
  have haux : (∑' k, timeWeight α k * auxSupply c γ η w k) +
      c.epsilon * (∑' k, timeWeight α k * coordinateSquare (auxResidual w' k)) ≤ 0 := by
    change (∑' k, timeWeight α k * (∑ b : Fin 2,
      blockSupply c b (auxPoint η' w' b) (auxNormal γ η' w' b) k)) + _ ≤ 0
    rw [tsum_totalSupply c α _ _ (auxPoint_summable hη hw) (auxNormal_summable hη hw γ)]
    exact auxiliary_supply_nonpositive c hα1 hc₀ hQ η' w' hη hw
  have hS := weighted_totals_prefix_error_le hbs hs hα0 hα1 (ℓ + 1)
    (auxSupply_eq_actual_after_prefix c γ η w)
  have hR := weighted_totals_prefix_error_le hbr hr hα0 hα1 1
    (fun k hk ↦ congrArg coordinateSquare (auxResidual_eq_actual_after_zero w k hk))
  simp only [Finset.sum_range_one] at hR
  have hR' := mul_le_mul_of_nonneg_left (abs_le.mp hR).1 c.epsilon_pos.le
  have hS' := (abs_le.mp hS).1
  change _ ≤ (∑ k ∈ Finset.range (ℓ + 1), |auxSupply c γ η w k - actualSupply c γ η w k|) +
    c.epsilon * |coordinateSquare (auxResidual w' 0) - coordinateSquare (actualResidual w 0)|
  dsimp only [auxSupply, actualSupply, timeWeight, η', w'] at haux hS' hR' ⊢
  linarith

/-- The origin pairing of the actual graph normal and position in block `b` at index `k`. -/
@[expose] noncomputable def originMerit {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ) (b : Fin 2) (k : ℕ) : ℝ :=
  dotProduct (actualNormal γ η w b k) (actualPoint η w b k)

/-- The sum of the two actual origin pairings at index `k`. -/
@[expose] noncomputable def totalMerit {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin 2, originMerit γ η w b k

/-- Under the unit-circle spectral supply bound, discounted square summability of the shifted
histories, subgradient membership at the fixed origin and along both actual histories, and
the blockwise discount-correction bound, the scaled discounted residual energy plus
`c.omega / 2` times the discounted total origin merit is bounded by the same finite prefix
correction for every admissible discount. -/
theorem initialized_merit_bound {m ℓ : ℕ} (c : LagWeights ℓ)
    {α γ c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 ≤ c₀)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 →
      (supplySymbol c α γ z -
        ((c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (η w : ℕ → Fin m → ℝ) (φ : Fin 2 → (Fin m → ℝ) → EReal)
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (φ b) (actualNormal γ η w b k) (actualPoint η w b k))
    (hη : SquareSummable α (fun k ↦ η (k + 1)))
    (hw : SquareSummable α (fun k ↦ w (k + 1)))
    (hcorrection : ∀ b, |discountCorrection c b α| ≤ c.omega / 2) :
    c.epsilon * (∑' k, timeWeight α k * coordinateSquare (actualResidual w k)) +
      (c.omega / 2) * (∑' k, timeWeight α k * totalMerit γ η w k) ≤
        initializationError c γ η w := by
  have hx := actualPoint_squareSummable η w hη hw
  have hg := actualNormal_squareSummable γ η w hη hw
  have hm (b : Fin 2) := summable_weighted_dot (hg b) (hx b)
  have hM : (∑' k, timeWeight α k * totalMerit γ η w k) =
      ∑ b : Fin 2, ∑' k, timeWeight α k * originMerit γ η w b k := by
    simp only [totalMerit, Finset.mul_sum]
    exact Summable.tsum_finsetSum (fun b _ ↦ hm b)
  have hS : (c.omega / 2) * (∑' k, timeWeight α k * totalMerit γ η w k) ≤
      ∑' k, timeWeight α k * actualSupply c γ η w k := by
    rw [hM, Finset.mul_sum]
    change _ ≤ ∑' k, timeWeight α k * (∑ b : Fin 2,
      blockSupply c b (actualPoint η w b) (actualNormal γ η w b) k)
    rw [tsum_totalSupply c α _ _ hx hg]
    exact Finset.sum_le_sum (fun b _ ↦
      (discounted_convex_supply c b (hzero b) (hgraph b) (hx b) (hg b) (hcorrection b)).2)
  have hb := initialized_supply_residual_bound c hα0 hα1 hc₀ hQ η w hη hw
  linarith

end ADMM.UnitCircle.Initialized
