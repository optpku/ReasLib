/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.CausalSeparation
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.ProximalSupply
public import ReasLib.Optimization.Algorithms.ADMM.DiscountedFeedback
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A priori bounds for discounted ADMM feedback

Nonnegative total supply and strict separation for the linear feedback operator
bound the square-summable forced input by an explicit constant times the
disturbance norm. The constant combines the feedback-operator bound with the
ratio of the lag-operator bound to the separation margin.

For closed proper convex objectives with zero subgradients at the origin, a
unit-circle coercivity bound and control of the discount correction give one
such constant for every homotopy parameter in `[0, 1]` at a fixed strict discount.
-/

public section

open scoped ENNReal ComplexOrder

namespace ADMM.UnitCircle.Causal

set_option maxHeartbeats 2000000 in
/-- For a square-summable output, nonnegative total paired supply and strict
feedback separation with margin `δ > 0` give an explicit a priori bound on
the norm of the forced feedback input in terms of the disturbance norm. -/
theorem norm_feedbackInput_le {m ℓ : ℕ} (c : LagWeights ℓ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (γ : ℝ)
    (e : lp (fun _ : ℕ ↦ BlockVector m) 2) (y : ℕ → BlockVector m) (hy : Memℓp y 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hnonneg : 0 ≤ pairedSupply c α ((e : ℕ → BlockVector m) + feedbackOperator α γ y) y
      ((lp.memℓp e).add (feedbackOperator_memℓp hα0 hα1 γ y hy)) hy)
    (hsep : pairedSupply c α (feedbackOperator α γ y) y
      (feedbackOperator_memℓp hα0 hα1 γ y hy) hy ≤ -δ * coordinateEnergy y hy) :
    ‖e + (⟨feedbackOperator α γ y, feedbackOperator_memℓp hα0 hα1 γ y hy⟩ :
      lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ≤
      (1 + 2 * (1 + α + 4 * |γ| * (α / (1 - α))) *
        (Fourier.lagUniformBound c α / δ)) * ‖e‖ := by
  let L := 1 + α + 4 * |γ| * (α / (1 - α))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ Fourier.lagUniformBound c α / δ :=
    div_nonneg (Fourier.lagUniformBound_pos c α).le hδ.le
  have hout := output_energy_bound_of_supply c α (feedbackOperator α γ y) (e : ℕ → BlockVector m) y
    (feedbackOperator_memℓp hα0 hα1 γ y hy) (lp.memℓp e) hy hδ hnonneg hsep
  have hybound : ‖(⟨y, hy⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ≤
      (Fourier.lagUniformBound c α / δ) * (2 * ‖e‖) := by
    exact (coordinateEnergy_sqrt_bounds y hy).1.trans (hout.trans
      (mul_le_mul_of_nonneg_left (coordinateEnergy_sqrt_bounds (e : ℕ → BlockVector m) (lp.memℓp e)).2 hB))
  calc
    _ ≤ ‖e‖ + ‖(⟨feedbackOperator α γ y, feedbackOperator_memℓp hα0 hα1 γ y hy⟩ :
        lp (fun _ : ℕ ↦ BlockVector m) 2)‖ := norm_add_le _ _
    _ ≤ ‖e‖ + L * ‖(⟨y, hy⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ :=
      add_le_add le_rfl (feedbackOperator_norm_le hα0 hα1 γ y hy)
    _ ≤ ‖e‖ + L * ((Fourier.lagUniformBound c α / δ) * (2 * ‖e‖)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hybound hL)
    _ = _ := by dsimp [L]; ring

/-- For closed proper convex block objectives with zero subgradients at the origin,
a strictly positive discount below one, the unit-circle semidefinite bound,
and the discount correction bound, a single positive constant bounds the
norm of every square-summable discounted reduced ADMM homotopy input by
that constant times the disturbance norm, uniformly for `τ ∈ [0, 1]`. -/
theorem exists_discountedInput_norm_bound {m ℓ : ℕ} (c : LagWeights ℓ)
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0)
    {α γ c₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₀ : 0 < c₀)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 →
      (supplySymbol c α γ z -
        ((c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (hcorrection : ∀ b, |Supply.discountCorrection c b α| ≤ c.omega / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ e : lp (fun _ : ℕ ↦ BlockVector m) 2,
      ∀ hv : Memℓp (discountedInput hφ α γ τ e) 2,
        ‖(⟨discountedInput hφ α γ τ e, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ≤ C * ‖e‖ := by
  let δ := c₀ * (1 - α) / 6
  have hδ : 0 < δ := div_pos (mul_pos hc₀ (sub_pos.mpr hα1)) (by norm_num)
  let C := 1 + 2 * (1 + α + 4 * |γ| * (α / (1 - α))) * (Fourier.lagUniformBound c α / δ)
  have hBpos := Fourier.lagUniformBound_pos c α
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro τ hτ e hv
  let v := discountedInput hφ α γ τ (e : ℕ → BlockVector m)
  let y := τ • discountedProx hφ α v
  have hy : Memℓp y 2 := (discountedProx_memℓp hφ hzero hα0 v hv).const_smul τ
  have hfeedback : v = (e : ℕ → BlockVector m) + feedbackOperator α γ y := by
    funext k
    have h := homotopyInput_equation (fun j b ↦ discountedProxBlock (hφ b) α j) α γ τ e k
    change v k = e k + τ • feedbackOperator α γ (discountedProx hφ α v) k at h
    have hsmul : feedbackOperator α γ y k =
        τ • feedbackOperator α γ (discountedProx hφ α v) k :=
      congrFun (feedbackOperator_smul α γ τ (discountedProx hφ α v)) k
    change v k = e k + feedbackOperator α γ y k
    rw [hsmul]
    exact h
  have hsign := pairedSupply_discountedProx_nonneg c hφ hzero hα0 τ hτ.1 hτ.2 v hv hcorrection
  have hsign' : 0 ≤ pairedSupply c α ((e : ℕ → BlockVector m) + feedbackOperator α γ y) y
      ((lp.memℓp e).add (feedbackOperator_memℓp hα0.le hα1 γ y hy)) hy := by
    rw [← pairedSupply_congr_input c α v _ y hv _ hy hfeedback]
    exact hsign
  have hsep := pairedSupply_feedback_le_neg_energy c hα0.le hα1 hc₀ hQ y hy
  have hn := norm_feedbackInput_le c hα0.le hα1 γ e y hy hδ hsign' hsep
  have heq : (⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2) =
      e + (⟨feedbackOperator α γ y, feedbackOperator_memℓp hα0.le hα1 γ y hy⟩ :
        lp (fun _ : ℕ ↦ BlockVector m) 2) := by
    apply lp.ext
    funext k
    exact congrFun hfeedback k
  rw [heq]
  exact hn

end ADMM.UnitCircle.Causal
