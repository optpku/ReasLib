module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseParameters
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Lyapunov
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.PrefixBounds
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Descent
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.MultiplierBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped InnerProductSpace LALM NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The augmented-Lagrangian sequence corrected by the squared preceding step,
weighted by the multiplier-primal constant divided by the penalty. -/
@[expose] noncomputable def baseLyapunov (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) : ℝ :=
  stepCorrectedPotential
    (fun i ↦ ℒ[f, c; params.rho](run.point i, run.multiplier i)) run.step
    (Base.multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound / params.rho) k

/-- The corrected potential is the augmented Lagrangian plus the weighted squared
norm of the step at the natural-number predecessor of the index. -/
theorem baseLyapunov_def (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) :
    run.baseLyapunov h params k =
      ℒ[f, c; params.rho](run.point k, run.multiplier k) +
        (Base.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step (k - 1)‖ ^ 2 := rfl

/-- A multiplier update increases the augmented Lagrangian by the squared
multiplier increment divided by the positive penalty. -/
theorem augmentedLagrangian_multiplier_succ_eq
    {rho beta : ℝ}
    (run : Run f c rho beta x₀ multiplier₀) (k : ℕ) :
    ℒ[f, c; rho](run.point (k + 1), run.multiplier (k + 1)) =
      ℒ[f, c; rho](run.point (k + 1), run.multiplier k) +
        ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / rho := by
  -- Expand the multiplier-dependent term and replace the update by its residual.
  rw [augmentedLagrangian_def, augmentedLagrangian_def, run.multiplier_succ,
    inner_add_left, inner_smul_left, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos run.rho_pos, real_inner_self_eq_norm_sq,
    starRingEnd_apply, star_trivial]
  -- Positivity of the penalty clears the sole denominator in the identity.
  field_simp [run.rho_pos.ne']
  ring

/-- The admissible parameter inequality bounds the
multiplier-primal coefficient after division by the penalty. -/
private lemma multiplierPrimalConstant_div_rho_le_beta_div_eight
    (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀) :
    Base.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho ≤
      params.beta / 8 := by
  -- Clear the positive proximal denominator in the admissibility certificate.
  have hscaled :
      8 * Base.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound ≤ params.rho * params.beta :=
    (div_le_iff₀ params.toAdmissibleParameters.spec.1.2.1).1
      params.multiplierPrimalConstant_le
  -- Clear the positive penalty denominator and normalize the scalar factors.
  apply (div_le_iff₀ params.toAdmissibleParameters.spec.1.2.2.1).2
  nlinarith

/-- A bounded multiplier gives the standard uniform
lower bound for the augmented Lagrangian on the regularity region. -/
private lemma augmentedLagrangian_lowerBound_of_norm_multiplier_le
    (h : EqualityConstrained.Regularity f c) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (B : ℝ)
    (hrho : 0 < rho) (hx : x ∈ h.region)
    (hmultiplier : ‖multiplier‖ ≤ B) (hB : 0 ≤ B) :
    h.objectiveLower - B ^ 2 / (2 * rho) ≤
      ℒ[f, c; rho](x, multiplier) := by
  -- Cauchy–Schwarz controls the possibly negative multiplier pairing.
  have hinner : -(‖multiplier‖ * ‖c x‖) ≤ ⟪multiplier, c x⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm multiplier (c x))
  -- Young's inequality completes the square against the quadratic penalty.
  have hyoung :
      2 * ‖c x‖ * ‖multiplier‖ ≤
        rho * ‖c x‖ ^ 2 + rho⁻¹ * ‖multiplier‖ ^ 2 :=
    two_mul_le_add_mul_sq hrho
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hyoungDivided := div_le_div_of_nonneg_right hyoung htwoNonneg
  have hyoungHalf :
      ‖multiplier‖ * ‖c x‖ ≤
        rho / 2 * ‖c x‖ ^ 2 + ‖multiplier‖ ^ 2 / (2 * rho) := by
    calc
      ‖multiplier‖ * ‖c x‖ = (2 * ‖c x‖ * ‖multiplier‖) / 2 := by ring
      _ ≤ (rho * ‖c x‖ ^ 2 + rho⁻¹ * ‖multiplier‖ ^ 2) / 2 :=
        hyoungDivided
      _ = rho / 2 * ‖c x‖ ^ 2 + ‖multiplier‖ ^ 2 / (2 * rho) := by
        field_simp [hrho.ne']
  have hmultiplierSq : ‖multiplier‖ ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (norm_nonneg multiplier) hB).2 hmultiplier
  have htwoRhoPos : 0 < 2 * rho := by positivity
  have hdiv :
      ‖multiplier‖ ^ 2 / (2 * rho) ≤ B ^ 2 / (2 * rho) :=
    (div_le_div_iff_of_pos_right htwoRhoPos).2 hmultiplierSq
  -- Combine the objective lower bound with the completed-square estimate.
  rw [augmentedLagrangian_def]
  have hobjective := h.objectiveLower_le x hx
  linarith

/-- On an admissible prefix, each positive-index Lyapunov step
decreases by at least `(params.beta / 4) * ‖run.step k‖ ^ 2`. -/
theorem baseLyapunovDescent (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix h N)
    (hk_pos : 1 ≤ k) (hk : k < N) :
    run.baseLyapunov h params (k + 1) ≤
      run.baseLyapunov h params k - (params.beta / 4) * ‖run.step k‖ ^ 2 := by
  have hbounds := run.admissiblePrefix_bounds h
    params.toAdmissibleParameters.spec.1.1.le
    params.norm_multiplier₀_le params.initialResidual_le
    params.comparisonBound_le params.parameterBound_le N h_admissible
  have hsegments := (run.isAdmissiblePrefix_iff h N).1 h_admissible
  have heffective := run.norm_effectiveMultiplier_le
    params.norm_multiplier₀_le params.initialResidual_le k
    (fun j hj ↦ hbounds.2 j (hj.trans hk.le))
  have hchange := run.augmentedLagrangianChange_le_of_bounds h k
    (hsegments k hk) (hbounds.1 k hk) heffective
  rw [← Base.modelConstant_def h (params.delta : ℝ) (params.rho : ℝ)
    (params.multiplierBound : ℝ)] at hchange
  have hmodelTerm :=
    mul_le_mul_of_nonneg_right params.modelConstant_le (sq_nonneg ‖run.step k‖)
  have hpenaltyNonneg :
      0 ≤ ((params.rho : ℝ) / 2) * ‖fderiv ℝ c (run.point k) (run.step k)‖ ^ 2 :=
    mul_nonneg (div_nonneg run.rho_pos.le (by norm_num)) (sq_nonneg _)
  have hproximalNonneg : 0 ≤ (params.beta : ℝ) * ‖run.step k‖ ^ 2 :=
    mul_nonneg run.beta_pos.le (sq_nonneg _)
  have hlagrangian :
      ℒ[f, c; params.rho](run.point (k + 1), run.multiplier k) ≤
        ℒ[f, c; params.rho](run.point k, run.multiplier k) -
          (params.beta / 2) * ‖run.step k‖ ^ 2 := by
    nlinarith only [hchange, hmodelTerm, hpenaltyNonneg, hproximalNonneg]
  have hkPrevious : k - 1 < N := by omega
  have hmultiplier := run.norm_multiplier_succ_sub_sq_le_of_step_bounds h
    params.delta params.multiplierBound hk_pos (hsegments k hk)
    (hsegments (k - 1) hkPrevious) (hbounds.1 k hk)
    (hbounds.1 (k - 1) hkPrevious) (hbounds.2 k hk.le)
  change ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 ≤
    Base.multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound *
        (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) at hmultiplier
  have hmultiplierDiv :
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho ≤
        (Base.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
            (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    have hdivided := (div_le_div_iff_of_pos_right run.rho_pos).2 hmultiplier
    calc
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho ≤
          (Base.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound *
              (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2)) / params.rho := hdivided
      _ = (Base.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) *
              (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by ring
  -- Parameter admissibility makes each current-step correction cost at most `beta / 8`.
  have hcoefficient := multiplierPrimalConstant_div_rho_le_beta_div_eight h params
  have hcurrent :
      (Base.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step k‖ ^ 2 ≤
        (params.beta / 8) * ‖run.step k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg _)
  -- The preceding-step term cancels, leaving the claimed quarter-beta decrease.
  rw [run.baseLyapunov_def, run.baseLyapunov_def,
    augmentedLagrangian_multiplier_succ_eq run, Nat.add_sub_cancel]
  nlinarith

/-- Every positive-index Lyapunov value in an admissible prefix
is at least the uniform Lyapunov lower bound. -/
theorem lyapunovLowerBoundValue_le_baseLyapunov (h : EqualityConstrained.Regularity f c)
    (params : Base.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix h N)
    (hk_pos : 1 ≤ k) (hk : k ≤ N) :
    lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho ≤ run.baseLyapunov h params k := by
  -- The right endpoint of the preceding admissible segment is `run.point k`.
  have hkPrevious : k - 1 < N := by omega
  have hsegment :=
    (run.isAdmissiblePrefix_iff h N).1 h_admissible (k - 1) hkPrevious
  have hx : run.point k ∈ h.region := by
    simpa only [Nat.sub_add_cancel hk_pos] using
      hsegment (right_mem_segment ℝ (run.point (k - 1)) (run.point ((k - 1) + 1)))
  have hbounds := run.admissiblePrefix_bounds h
    params.toAdmissibleParameters.spec.1.1.le
    params.norm_multiplier₀_le params.initialResidual_le
    params.comparisonBound_le params.parameterBound_le N h_admissible
  have hmultiplier := hbounds.2 k hk
  -- Completion of squares supplies the lower bound for the augmented term.
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hlower := augmentedLagrangian_lowerBound_of_norm_multiplier_le h params.rho
    (run.point k) (run.multiplier k) params.multiplierBound run.rho_pos hx
    hmultiplier hboundNonneg
  have hconstantNonneg :
      0 ≤ Base.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [Base.multiplierPrimalConstant_def]
    positivity
  have hcorrectionNonneg :
      0 ≤ (Base.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step (k - 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg run.rho_pos.le) (sq_nonneg _)
  -- Adding the nonnegative Lyapunov correction preserves the uniform bound.
  rw [lyapunovLowerBoundValue_def, run.baseLyapunov_def]
  linarith

end LALM.Run

end
