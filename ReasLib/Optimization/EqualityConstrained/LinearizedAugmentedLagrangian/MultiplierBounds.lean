/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ComparisonConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplier increments in fixed-penalty LALM

Subtracting adjacent perturbed stationarity identities expresses the
constraint-gradient image of the multiplier increment in terms of the two steps,
constraint linearization errors, and gradient changes. When both step segments
lie in the regularity region and the step norms and current multiplier are
bounded, the constraint-gradient lower bound controls the squared multiplier
increment by the sum of the two squared step norms times an explicit constant.
-/

public section

open scoped NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

variable {ρ β : ℝ}

/-- Subtracting the perturbed multiplier identities at successive iterations expresses the
constraint-gradient image of the multiplier increment in terms of the two steps,
the linearization errors, and the changes in the gradients. -/
private lemma constraintGradientMultiplierIncrement
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) (hk_pos : 1 ≤ k) :
    EqualityConstrained.constraintGradient c (run.point k)
        (run.multiplier (k + 1) - run.multiplier k) =
      (-β • run.step k +
          ρ • EqualityConstrained.constraintGradient c (run.point k) (run.error k)) +
        (β • run.step (k - 1) -
          ρ • EqualityConstrained.constraintGradient c (run.point (k - 1))
            (run.error (k - 1))) +
        (gradient f (run.point (k - 1)) - gradient f (run.point k)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)) (run.multiplier k) := by
  -- Normalize the predecessor successor before subtracting the two identities.
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hcurrent := run.perturbedMultiplierIdentity k
  have hprevious := run.perturbedMultiplierIdentity (k - 1)
  rw [hpred] at hprevious
  simp only [map_sub, sub_apply]
  linear_combination (norm := module) hcurrent - hprevious

/-- On a segment contained in the regularity region, a step bounded by `Δ`
controls the scaled constraint-gradient image of its linearization error. -/
theorem norm_scaled_constraintGradient_error_le
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀) {Δ : ℝ}
    (j : ℕ)
    (hsegment : segment ℝ (run.point j) (run.point (j + 1)) ⊆ h.region)
    (hstep : ‖run.step j‖ ≤ Δ) :
    ‖ρ •
        EqualityConstrained.constraintGradient c (run.point j) (run.error j)‖ ≤
      ρ * h.constraintGradientBound * linearizationConstant h * Δ *
        ‖run.step j‖ := by
  -- Bound the operator application and then insert the quadratic error estimate.
  have hx : run.point j ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hoperator := h.norm_constraintGradient_le (run.point j) hx
  have herror := run.error_le h j hsegment
  have happlication :
      ‖EqualityConstrained.constraintGradient c (run.point j) (run.error j)‖ ≤
        h.constraintGradientBound * ‖run.error j‖ :=
    (EqualityConstrained.constraintGradient c (run.point j)).le_opNorm (run.error j) |>.trans
      (mul_le_mul_of_nonneg_right hoperator (norm_nonneg _))
  have hlinearized :
      ‖EqualityConstrained.constraintGradient c (run.point j) (run.error j)‖ ≤
        h.constraintGradientBound *
          (linearizationConstant h * ‖run.step j‖ ^ 2) :=
    happlication.trans
      (mul_le_mul_of_nonneg_left herror (NNReal.coe_nonneg h.constraintGradientBound))
  have hstepProduct :
      ‖run.step j‖ * ‖run.step j‖ ≤ Δ * ‖run.step j‖ :=
    mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  have hcoefficientNonneg :
      0 ≤ ρ * h.constraintGradientBound * linearizationConstant h :=
    mul_nonneg (mul_nonneg run.rho_pos.le h.constraintGradientBound.coe_nonneg)
      (linearizationConstant h).coe_nonneg
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
  calc
    ρ *
        ‖EqualityConstrained.constraintGradient c (run.point j) (run.error j)‖ ≤
        ρ *
          (h.constraintGradientBound *
            (linearizationConstant h * ‖run.step j‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hlinearized run.rho_pos.le
    _ = (ρ * h.constraintGradientBound * linearizationConstant h) *
        (‖run.step j‖ * ‖run.step j‖) := by ring
    _ ≤ (ρ * h.constraintGradientBound * linearizationConstant h) *
        (Δ * ‖run.step j‖) :=
      mul_le_mul_of_nonneg_left hstepProduct hcoefficientNonneg
    _ = ρ * h.constraintGradientBound * linearizationConstant h * Δ *
        ‖run.step j‖ := by ring

/-- With both iteration segments in the regularity region and bounds on both steps
and the current multiplier, the constraint-gradient image of the multiplier
increment is bounded by a weighted sum of the current and preceding step norms. -/
private lemma normConstraintGradientMultiplierIncrement_le
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀) (Δ Λ : ℝ)
    {k : ℕ} (hk_pos : 1 ≤ k)
    (hsegmentCurrent : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hsegmentPrevious : segment ℝ (run.point (k - 1)) (run.point (k - 1 + 1)) ⊆ h.region)
    (hstepCurrent : ‖run.step k‖ ≤ Δ) (hstepPrevious : ‖run.step (k - 1)‖ ≤ Δ)
    (hmultiplier : ‖run.multiplier k‖ ≤ Λ) :
    ‖EqualityConstrained.constraintGradient c (run.point k)
        (run.multiplier (k + 1) - run.multiplier k)‖ ≤
      Uncorrected.primalConstant h Δ β ρ * ‖run.step k‖ +
        Uncorrected.primalComparisonConstant h Δ β ρ Λ * ‖run.step (k - 1)‖ := by
  let A := Uncorrected.primalConstant h Δ β ρ
  let B := Uncorrected.primalComparisonConstant h Δ β ρ Λ
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hxCurrent : run.point k ∈ h.region :=
    hsegmentCurrent (left_mem_segment ℝ _ _)
  have hxPrevious : run.point (k - 1) ∈ h.region :=
    hsegmentPrevious (left_mem_segment ℝ _ _)
  have herrorCurrent :=
    norm_scaled_constraintGradient_error_le h run k hsegmentCurrent hstepCurrent
  have herrorPrevious :=
    norm_scaled_constraintGradient_error_le h run (k - 1) hsegmentPrevious hstepPrevious
  -- The point update identifies both regularity distances with the preceding step norm.
  have hpointDistance :
      dist (run.point (k - 1)) (run.point k) = ‖run.step (k - 1)‖ := by
    calc
      dist (run.point (k - 1)) (run.point k) =
          dist (run.point (k - 1)) (run.point (k - 1 + 1)) := by rw [hpred]
      _ = ‖run.step (k - 1)‖ := by
        rw [run.point_succ, dist_eq_norm, norm_sub_rev, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (run.point (k - 1)) - gradient f (run.point k)‖ ≤
        h.gradientLipschitz * ‖run.step (k - 1)‖ := by
    calc
      ‖gradient f (run.point (k - 1)) - gradient f (run.point k)‖ =
          dist (gradient f (run.point (k - 1))) (gradient f (run.point k)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz * dist (run.point (k - 1)) (run.point k) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k - 1)) hxPrevious (run.point k) hxCurrent
      _ = h.gradientLipschitz * ‖run.step (k - 1)‖ := by rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)‖ ≤
        h.constraintGradientLipschitz * ‖run.step (k - 1)‖ := by
    calc
      ‖EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)‖ =
          dist (EqualityConstrained.constraintGradient c (run.point (k - 1)))
            (EqualityConstrained.constraintGradient c (run.point k)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.constraintGradientLipschitz *
          dist (run.point (k - 1)) (run.point k) :=
        h.lipschitzOn_constraintGradient.dist_le_mul
          (run.point (k - 1)) hxPrevious (run.point k) hxCurrent
      _ = h.constraintGradientLipschitz * ‖run.step (k - 1)‖ := by
        rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)) (run.multiplier k)‖ ≤
        h.constraintGradientLipschitz * Λ *
          ‖run.step (k - 1)‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)) (run.multiplier k)‖ ≤
          ‖EqualityConstrained.constraintGradient c (run.point (k - 1)) -
            EqualityConstrained.constraintGradient c (run.point k)‖ *
              ‖run.multiplier k‖ :=
        (EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)).le_opNorm
            (run.multiplier k)
      _ ≤ (h.constraintGradientLipschitz * ‖run.step (k - 1)‖) *
          Λ :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * Λ *
          ‖run.step (k - 1)‖ := by ring
  -- Each error-step pair contributes exactly the primal coefficient `A`.
  have hcurrentPair :
      ‖-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ ≤
        A * ‖run.step k‖ := by
    calc
      ‖-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ ≤
          ‖-β • run.step k‖ +
            ‖ρ •
              EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ :=
        norm_add_le _ _
      _ = β * ‖run.step k‖ +
          ‖ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos run.beta_pos]
      _ ≤ β * ‖run.step k‖ +
          ρ * h.constraintGradientBound * linearizationConstant h * Δ *
            ‖run.step k‖ := add_le_add_right herrorCurrent _
      _ = A * ‖run.step k‖ := by
        dsimp only [A, Uncorrected.primalConstant]
        ring
  have hpreviousPair :
      ‖β • run.step (k - 1) -
          ρ • EqualityConstrained.constraintGradient c
            (run.point (k - 1)) (run.error (k - 1))‖ ≤
        A *
          ‖run.step (k - 1)‖ := by
    calc
      ‖β • run.step (k - 1) -
          ρ • EqualityConstrained.constraintGradient c
            (run.point (k - 1)) (run.error (k - 1))‖ ≤
          ‖β • run.step (k - 1)‖ +
            ‖ρ • EqualityConstrained.constraintGradient c
              (run.point (k - 1)) (run.error (k - 1))‖ := norm_sub_le _ _
      _ = β * ‖run.step (k - 1)‖ +
          ‖ρ • EqualityConstrained.constraintGradient c
            (run.point (k - 1)) (run.error (k - 1))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.beta_pos]
      _ ≤ β * ‖run.step (k - 1)‖ +
          ρ * h.constraintGradientBound * linearizationConstant h * Δ *
            ‖run.step (k - 1)‖ := add_le_add_right herrorPrevious _
      _ = A *
          ‖run.step (k - 1)‖ := by
        dsimp only [A, Uncorrected.primalConstant]
        ring
  -- Substitute the identity, apply the four termwise estimates, and collect coefficients.
  rw [constraintGradientMultiplierIncrement run k hk_pos]
  calc
    ‖(-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)) +
        (β • run.step (k - 1) -
          ρ • EqualityConstrained.constraintGradient c (run.point (k - 1))
            (run.error (k - 1))) +
        (gradient f (run.point (k - 1)) - gradient f (run.point k)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)) (run.multiplier k)‖ ≤
        ‖-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ +
        ‖β • run.step (k - 1) -
          ρ • EqualityConstrained.constraintGradient c (run.point (k - 1))
            (run.error (k - 1))‖ +
        ‖gradient f (run.point (k - 1)) - gradient f (run.point k)‖ +
        ‖(EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)) (run.multiplier k)‖ := by
      have hfirst := norm_add_le
        (-β • run.step k +
          ρ • EqualityConstrained.constraintGradient c
            (run.point k) (run.error k))
        (β • run.step (k - 1) -
          ρ • EqualityConstrained.constraintGradient c
            (run.point (k - 1)) (run.error (k - 1)))
      have hsecond := norm_add_le
        ((-β • run.step k +
            ρ • EqualityConstrained.constraintGradient c
              (run.point k) (run.error k)) +
          (β • run.step (k - 1) -
            ρ • EqualityConstrained.constraintGradient c
              (run.point (k - 1)) (run.error (k - 1))))
        (gradient f (run.point (k - 1)) - gradient f (run.point k))
      have hthird := norm_add_le
        (((-β • run.step k +
              ρ • EqualityConstrained.constraintGradient c
                (run.point k) (run.error k)) +
            (β • run.step (k - 1) -
              ρ • EqualityConstrained.constraintGradient c
                (run.point (k - 1)) (run.error (k - 1)))) +
          (gradient f (run.point (k - 1)) - gradient f (run.point k)))
        ((EqualityConstrained.constraintGradient c (run.point (k - 1)) -
          EqualityConstrained.constraintGradient c (run.point k)) (run.multiplier k))
      linarith
    _ ≤ A * ‖run.step k‖ +
        A * ‖run.step (k - 1)‖ +
        h.gradientLipschitz * ‖run.step (k - 1)‖ +
        h.constraintGradientLipschitz * Λ *
          ‖run.step (k - 1)‖ :=
      add_le_add (add_le_add (add_le_add hcurrentPair hpreviousPair) hgradientDifference)
        hoperatorApplied
    _ = A * ‖run.step k‖ +
        B * ‖run.step (k - 1)‖ := by
      dsimp only [A, B, Uncorrected.primalComparisonConstant]
      ring

/-- For a fixed-penalty linearized augmented Lagrangian run, assume that both
successive iteration segments lie in the regularity region, both step norms are
at most `Δ`, and the current multiplier norm is at most `Λ`. At a positive
iteration index, the squared multiplier increment is bounded by the sum of the
two squared step norms times four times the larger squared comparison coefficient
divided by the squared LICQ modulus. -/
theorem norm_multiplier_succ_sub_sq_le_of_step_bounds
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀) (Δ Λ : ℝ)
    {k : ℕ} (hk_pos : 1 ≤ k)
    (hsegmentCurrent : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hsegmentPrevious : segment ℝ (run.point (k - 1)) (run.point (k - 1 + 1)) ⊆ h.region)
    (hstepCurrent : ‖run.step k‖ ≤ Δ) (hstepPrevious : ‖run.step (k - 1)‖ ≤ Δ)
    (hmultiplier : ‖run.multiplier k‖ ≤ Λ) :
    ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 ≤
      Uncorrected.multiplierPrimalConstant h Δ β ρ Λ *
        (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
  let A := Uncorrected.primalConstant h Δ β ρ
  let B := Uncorrected.primalComparisonConstant h Δ β ρ Λ
  -- LICQ converts the comparison estimate on the constraint-gradient image into a
  -- scalar estimate for the multiplier increment itself.
  have hx : run.point k ∈ h.region := hsegmentCurrent (left_mem_segment ℝ _ _)
  have hcomparison :=
    normConstraintGradientMultiplierIncrement_le h run Δ Λ hk_pos hsegmentCurrent
      hsegmentPrevious hstepCurrent hstepPrevious hmultiplier
  have hlicq := h.licqLowerBound (run.point k) hx
    (run.multiplier (k + 1) - run.multiplier k)
  have hscaled := hlicq.trans hcomparison
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans hstepCurrent
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hmultiplier
  have hρ : 0 < ρ := run.rho_pos
  have hβ : 0 < β := run.beta_pos
  have hprimalNonneg : 0 ≤ A := by
    dsimp only [A, Uncorrected.primalConstant]
    positivity
  have hcomparisonNonneg : 0 ≤ B := by
    dsimp only [B, Uncorrected.primalComparisonConstant]
    exact
      add_nonneg (add_nonneg hprimalNonneg h.gradientLipschitz.coe_nonneg)
        (mul_nonneg h.constraintGradientLipschitz.coe_nonneg hΛ)
  have hlicqPos : 0 < (h.licqModulus : ℝ) :=
    NNReal.coe_pos.2 h.licqModulus_pos
  have hleftNonneg :
      0 ≤ (h.licqModulus : ℝ) *
        ‖run.multiplier (k + 1) - run.multiplier k‖ :=
    mul_nonneg hlicqPos.le (norm_nonneg _)
  have hrightNonneg :
      0 ≤ A * ‖run.step k‖ +
        B * ‖run.step (k - 1)‖ :=
    add_nonneg (mul_nonneg hprimalNonneg (norm_nonneg _))
      (mul_nonneg hcomparisonNonneg (norm_nonneg _))
  have hscaledSquare :
      ((h.licqModulus : ℝ) *
          ‖run.multiplier (k + 1) - run.multiplier k‖) ^ 2 ≤
        (A * ‖run.step k‖ +
          B * ‖run.step (k - 1)‖) ^ 2 :=
    (sq_le_sq₀ hleftNonneg hrightNonneg).2 hscaled
  -- Bound the two squared coefficients by their maximum and use the elementary
  -- two-term square estimate.
  have hprimalMax :
      A ^ 2 ≤
        max (A ^ 2) (B ^ 2) := le_max_left _ _
  have hcomparisonMax :
      B ^ 2 ≤
        max (A ^ 2) (B ^ 2) := le_max_right _ _
  have hcurrentTerm :
      (A * ‖run.step k‖) ^ 2 ≤
        max (A ^ 2) (B ^ 2) * ‖run.step k‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hprimalMax (sq_nonneg _)
  have hpreviousTerm :
      (B * ‖run.step (k - 1)‖) ^ 2 ≤
        max (A ^ 2) (B ^ 2) * ‖run.step (k - 1)‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hcomparisonMax (sq_nonneg _)
  have htwoTermSquare :
      (A * ‖run.step k‖ +
          B * ‖run.step (k - 1)‖) ^ 2 ≤
        2 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    calc
      (A * ‖run.step k‖ +
          B * ‖run.step (k - 1)‖) ^ 2 ≤
          2 * ((A *
              ‖run.step k‖) ^ 2 +
            (B * ‖run.step (k - 1)‖) ^ 2) := by
        nlinarith [sq_nonneg
          (A * ‖run.step k‖ -
            B * ‖run.step (k - 1)‖)]
      _ ≤ 2 *
          (max (A ^ 2) (B ^ 2) * ‖run.step k‖ ^ 2 +
            max (A ^ 2) (B ^ 2) * ‖run.step (k - 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hcurrentTerm hpreviousTerm) (by norm_num)
      _ = 2 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by ring
  have hmaxProductNonneg :
      0 ≤ max (A ^ 2) (B ^ 2) *
        (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) :=
    mul_nonneg ((sq_nonneg _).trans (le_max_left _ _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hscaledFinal :
      (h.licqModulus : ℝ) ^ 2 *
          ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 ≤
        4 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    calc
      (h.licqModulus : ℝ) ^ 2 *
          ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 =
          ((h.licqModulus : ℝ) *
            ‖run.multiplier (k + 1) - run.multiplier k‖) ^ 2 := by ring
      _ ≤ (A * ‖run.step k‖ +
          B * ‖run.step (k - 1)‖) ^ 2 := hscaledSquare
      _ ≤ 2 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := htwoTermSquare
      _ ≤ 4 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
        nlinarith
  have hlicqSquarePos : 0 < (h.licqModulus : ℝ) ^ 2 := sq_pos_of_pos hlicqPos
  have hdivided :
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 ≤
        (4 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2)) /
            (h.licqModulus : ℝ) ^ 2 := by
    rw [le_div_iff₀ hlicqSquarePos]
    simpa only [mul_comm] using hscaledFinal
  rw [Uncorrected.multiplierPrimalConstant]
  calc
    ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 ≤
        (4 * max (A ^ 2) (B ^ 2) *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2)) /
            (h.licqModulus : ℝ) ^ 2 := hdivided
    _ = (4 / (h.licqModulus : ℝ) ^ 2) *
        max (A ^ 2) (B ^ 2) *
        (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by ring

end LALM.Run

end
