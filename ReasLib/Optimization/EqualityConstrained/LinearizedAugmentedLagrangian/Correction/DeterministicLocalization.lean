/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionDescent
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPrefixBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionMultiplierBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic localization of corrected runs

Within an admissible finite prefix, the corrected Lyapunov bound controls
the objective value and the constraint norm at every iterate. These
bounds place the last point in the deterministic localization sublevel.
The region condition then supplies space for the next trial and
second-order correction segments, so induction gives admissibility of
every finite prefix.
-/

public section

open Filter Topology
open scoped BigOperators InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace Run

/-- Every positive corrected Lyapunov value in an
admissible finite prefix is bounded by the corrected initial potential. -/
private lemma lyapunov_le_initialPotentialBound_of_prefix
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (hPrefix : run.IsAdmissiblePrefix h N)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ N) :
    run.lyapunov h params k ≤ initialPotentialBound h params := by
  have hOneLeN : 1 ≤ N := hk_pos.trans hk_le
  have hadm := (run.isAdmissiblePrefix_iff h N).1 hPrefix 0 (by omega)
  have hstep := run.norm_baseStep_le h params hPrefix (k := 0) (by omega)
  have hmultiplierZero := run.norm_multiplier_le h params hPrefix (k := 0) (by omega)
  have hmultiplierOne := run.norm_multiplier_le h params hPrefix (k := 1) hOneLeN
  -- The two corrected segments initialize the objective at the `χᶜᵒʳ Δ` scale.
  have hobjectiveIncrement :=
    normObjectiveChangeAlongCorrectedStep_le h params (run.point 0) (run.baseStep 0)
      hadm hstep
  rw [← run.point_succ 0] at hobjectiveIncrement
  have hsignedObjective :
      f (run.point 1) - f (run.point 0) ≤
        ‖f (run.point 1) - f (run.point 0)‖ := by
    simpa only [Real.norm_eq_abs] using
      le_abs_self (f (run.point 1) - f (run.point 0))
  have hfactorNonneg : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hgradientFactorNonneg :
      0 ≤ (h.gradientBound : ℝ) * displacementFactor h params.delta :=
    mul_nonneg (NNReal.coe_nonneg _) hfactorNonneg
  have hgradientStep :
      h.gradientBound * displacementFactor h params.delta * ‖run.baseStep 0‖ ≤
        h.gradientBound * displacementFactor h params.delta * params.delta :=
    mul_le_mul_of_nonneg_left hstep hgradientFactorNonneg
  have hobjective :
      f (run.point 1) ≤
        f x₀ + h.gradientBound * displacementFactor h params.delta * params.delta := by
    rw [run.point_zero] at hobjectiveIncrement hsignedObjective
    linarith
  -- The multiplier update bounds the first scaled constraint residual by `2 Λ`.
  have hresidualIdentity :
      (params.rho : ℝ) • c (run.point 1) =
        run.multiplier 1 - run.multiplier 0 := by
    rw [run.multiplier_succ_eq_add 0]
    module
  have hscaledResidual :
      params.rho * ‖c (run.point 1)‖ ≤ 2 * params.multiplierBound := by
    calc
      params.rho * ‖c (run.point 1)‖ =
          ‖(params.rho : ℝ) • c (run.point 1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
      _ = ‖run.multiplier 1 - run.multiplier 0‖ :=
        congrArg norm hresidualIdentity
      _ ≤ ‖run.multiplier 1‖ + ‖run.multiplier 0‖ := norm_sub_le _ _
      _ ≤ 2 * params.multiplierBound := by linarith
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinnerBound :
      ⟪run.multiplier 1, c (run.point 1)⟫_ℝ ≤
        params.multiplierBound * ‖c (run.point 1)‖ := by
    calc
      ⟪run.multiplier 1, c (run.point 1)⟫_ℝ ≤
          ‖run.multiplier 1‖ * ‖c (run.point 1)‖ := real_inner_le_norm _ _
      _ ≤ params.multiplierBound * ‖c (run.point 1)‖ :=
        mul_le_mul_of_nonneg_right hmultiplierOne (norm_nonneg _)
  have hinnerScaled :
      params.rho * ⟪run.multiplier 1, c (run.point 1)⟫_ℝ ≤
        2 * params.multiplierBound ^ 2 := by
    have hinnerRho := mul_le_mul_of_nonneg_left hinnerBound run.rho_pos.le
    have hresidualBound := mul_le_mul_of_nonneg_left hscaledResidual hboundNonneg
    nlinarith
  have hscaledResidualSq :
      (params.rho * ‖c (run.point 1)‖) ^ 2 ≤
        (2 * params.multiplierBound) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg run.rho_pos.le (norm_nonneg _))
      (mul_nonneg (by norm_num) hboundNonneg)).2 hscaledResidual
  have hconstraintContribution :
      ⟪run.multiplier 1, c (run.point 1)⟫_ℝ +
          params.rho / 2 * ‖c (run.point 1)‖ ^ 2 ≤
        4 * params.multiplierBound ^ 2 / params.rho := by
    apply (le_div_iff₀ run.rho_pos).2
    nlinarith
  -- The nonnegative Lyapunov correction is bounded at the base-step radius.
  have hconstantNonneg :
      0 ≤ multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [multiplierPrimalConstant_def]
    positivity
  have hstepSq : ‖run.baseStep 0‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have hcorrection :
      (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.baseStep 0‖ ^ 2 ≤
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 :=
    mul_le_mul_of_nonneg_left hstepSq
      (div_nonneg hconstantNonneg run.rho_pos.le)
  have hbase :
      run.lyapunov h params 1 ≤ initialPotentialBound h params := by
    rw [run.lyapunov_def, augmentedLagrangian_def, initialPotentialBound_def]
    norm_num only [Nat.reduceSub]
    linarith
  -- Lyapunov descent propagates the initialized bound across the prefix.
  revert hk_le
  induction k, hk_pos using Nat.le_induction with
  | base =>
      intro hk_le
      exact hbase
  | succ k hk_pos hprevious =>
      intro hkNextLe
      have hklt : k < N := by omega
      have hdescent := run.lyapunov_succ_le h params hPrefix hk_pos hklt
      have hdropNonneg :
          0 ≤ (params.beta / 4) * ‖run.baseStep k‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hpreviousBound := hprevious (by omega)
      linarith

/-- Every point of an admissible corrected prefix
obeys the corrected deterministic objective threshold. -/
theorem objective_le_deterministicBound_of_prefix
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (hPrefix : run.IsAdmissiblePrefix h N) (hk : k ≤ N) :
    f (run.point k) ≤ deterministicObjectiveBound h params := by
  have hconstantNonneg :
      0 ≤ multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [multiplierPrimalConstant_def]
    positivity
  by_cases hkzero : k = 0
  · -- At index zero every correction in the deterministic bound is nonnegative.
    subst k
    rw [run.point_zero, deterministicObjectiveBound_def, initialPotentialBound_def]
    have hgradientTerm :
        0 ≤ (h.gradientBound : ℝ) * displacementFactor h params.delta *
          params.delta := by
      rw [displacementFactor_def, stepConstant_def]
      positivity
    have hresidualTerm :
        0 ≤ 4 * (params.multiplierBound : ℝ) ^ 2 / params.rho := by positivity
    have hcorrectionTerm :
        0 ≤ (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * (params.delta : ℝ) ^ 2 :=
      mul_nonneg (div_nonneg hconstantNonneg run.rho_pos.le) (sq_nonneg _)
    have hmultiplierTerm :
        0 ≤ (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) := by positivity
    linarith
  · -- At positive indices, complete the multiplier square in the Lyapunov bound.
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hkzero
    have hphi :=
      lyapunov_le_initialPotentialBound_of_prefix h params run hPrefix hk_pos hk
    have hmultiplier := run.norm_multiplier_le h params hPrefix hk
    have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
    have hinner :
        -(‖run.multiplier k‖ * ‖c (run.point k)‖) ≤
          ⟪run.multiplier k, c (run.point k)⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hyoung :
        2 * ‖c (run.point k)‖ * ‖run.multiplier k‖ ≤
          params.rho * ‖c (run.point k)‖ ^ 2 +
            (params.rho : ℝ)⁻¹ * ‖run.multiplier k‖ ^ 2 :=
      two_mul_le_add_mul_sq run.rho_pos
    have hyoungDivided :=
      div_le_div_of_nonneg_right hyoung (by norm_num : (0 : ℝ) ≤ 2)
    have hyoungHalf :
        ‖run.multiplier k‖ * ‖c (run.point k)‖ ≤
          params.rho / 2 * ‖c (run.point k)‖ ^ 2 +
            ‖run.multiplier k‖ ^ 2 / (2 * params.rho) := by
      calc
        ‖run.multiplier k‖ * ‖c (run.point k)‖ =
            (2 * ‖c (run.point k)‖ * ‖run.multiplier k‖) / 2 := by ring
        _ ≤ (params.rho * ‖c (run.point k)‖ ^ 2 +
              (params.rho : ℝ)⁻¹ * ‖run.multiplier k‖ ^ 2) / 2 :=
          hyoungDivided
        _ = params.rho / 2 * ‖c (run.point k)‖ ^ 2 +
              ‖run.multiplier k‖ ^ 2 / (2 * params.rho) := by
          field_simp [run.rho_pos.ne']
    have hmultiplierSq :
        ‖run.multiplier k‖ ^ 2 ≤ (params.multiplierBound : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hboundNonneg).2 hmultiplier
    have hdiv :
        ‖run.multiplier k‖ ^ 2 / (2 * (params.rho : ℝ)) ≤
          (params.multiplierBound : ℝ) ^ 2 / (2 * (params.rho : ℝ)) :=
      (div_le_div_iff_of_pos_right (mul_pos (by norm_num) run.rho_pos)).2
        hmultiplierSq
    have hcorrectionNonneg :
        0 ≤ (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) * ‖run.baseStep (k - 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg hconstantNonneg run.rho_pos.le) (sq_nonneg _)
    rw [run.lyapunov_def, augmentedLagrangian_def] at hphi
    rw [deterministicObjectiveBound_def]
    linarith

/-- Every point in an admissible corrected prefix
satisfies the feasibility bound used by the deterministic localization set. -/
theorem constraintNorm_le_localizationBound_of_prefix
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (hPrefix : run.IsAdmissiblePrefix h N) (hk : k ≤ N) :
    ‖c (run.point k)‖ ≤ 2 * params.multiplierBound / params.rho := by
  by_cases hkzero : k = 0
  · subst k
    rw [run.point_zero]
    apply (le_div_iff₀ run.rho_pos).2
    have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
    linarith [params.initialResidual_le]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkzero
    have hj : j ≤ N := by omega
    have hprevious := run.norm_multiplier_le h params hPrefix hj
    have hcurrent := run.norm_multiplier_le h params hPrefix hk
    have hresidualIdentity :
        (params.rho : ℝ) • c (run.point (j + 1)) =
          run.multiplier (j + 1) - run.multiplier j := by
      rw [run.multiplier_succ_eq_add j]
      module
    apply (le_div_iff₀ run.rho_pos).2
    calc
      ‖c (run.point (j + 1))‖ * params.rho =
          params.rho * ‖c (run.point (j + 1))‖ := by ring
      _ = ‖(params.rho : ℝ) • c (run.point (j + 1))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
      _ = ‖run.multiplier (j + 1) - run.multiplier j‖ :=
        congrArg norm hresidualIdentity
      _ ≤ ‖run.multiplier (j + 1)‖ + ‖run.multiplier j‖ := norm_sub_le _ _
      _ ≤ 2 * params.multiplierBound := by linarith

/-- The corrected deterministic region condition
makes every finite corrected prefix admissible. -/
theorem allPrefixesAdmissible
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (N : ℕ) : run.IsAdmissiblePrefix h N := by
  -- Extend one prefix using its objective and multiplier invariants.
  induction N with
  | zero =>
      exact (run.isAdmissiblePrefix_iff h 0).2 fun k hk ↦ by omega
  | succ N hPrefix =>
      apply (run.isAdmissiblePrefix_iff h (N + 1)).2
      intro k hk
      by_cases hkOld : k < N
      · exact (run.isAdmissiblePrefix_iff h N).1 hPrefix k hkOld
      · have hkeq : k = N := by omega
        subst k
        have hobjective :=
          objective_le_deterministicBound_of_prefix h params run hPrefix
            (Nat.le_refl N)
        have hconstraint :=
          constraintNorm_le_localizationBound_of_prefix h params run hPrefix
            (Nat.le_refl N)
        have hsublevel : run.point N ∈ deterministicSublevel h params :=
          (mem_deterministicSublevel h params (run.point N)).2
            ⟨hobjective, hconstraint⟩
        have hxRegion : run.point N ∈ h.region := by
          apply (deterministicRegionCondition_iff h params).1 h_region
          exact Metric.self_subset_cthickening
            (deterministicSublevel h params) hsublevel
        have hMultiplier :
            ∀ j ≤ N, ‖run.multiplier j‖ ≤ params.multiplierBound :=
          fun j hj ↦ run.norm_multiplier_le h params hPrefix hj
        have hstep :=
          norm_baseStep_le_of_mem_region_of_multiplier_bounds h params run N
            hxRegion hMultiplier
        apply isAdmissible_of_cthickening_subset h params.delta
          (deterministicSublevel h params) (run.point N) (run.baseStep N) _ hsublevel hstep
        simpa only [localizationRadius_def] using
          (deterministicRegionCondition_iff h params).1 h_region

end Run

end LALM.Correction

end
