/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Localization
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.PrefixBounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization of deterministic LALM runs

The deterministic localization set bounds the objective and constraint
norm. If the regularity region contains the closed step-radius thickening
of this set, the bounds on a finite prefix place its endpoint in the set
and keep the next segment in the regularity region.

Induction gives global admissibility and uniform bounds on the steps,
multipliers, objective values, and constraint norms. The positive-index
Lyapunov values are bounded by the initial potential allowance.
-/

public section

open scoped InnerProductSpace NNReal

namespace LALM.Base

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The deterministic initial-potential bound determined by the regularity data and
chosen NR-LALM parameters. -/
@[expose] noncomputable def initialPotentialBound (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  Localization.initialPotentialBound (f x₀) h.gradientBound params.delta params.rho
    params.multiplierBound
    (multiplierPrimalConstant h params.delta params.beta params.rho params.multiplierBound)

/-- The initial-potential bound has the explicit formula in terms of the initial objective,
step radius, penalty, and multiplier bound. -/
theorem initialPotentialBound_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    initialPotentialBound h params =
      f x₀ + h.gradientBound * params.delta +
        4 * params.multiplierBound ^ 2 / params.rho +
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 :=
  Localization.initialPotentialBound_def (f x₀) h.gradientBound params.delta params.rho
    params.multiplierBound
    (multiplierPrimalConstant h params.delta params.beta params.rho params.multiplierBound)

/-- The deterministic objective threshold obtained from the initial-potential
bound and the multiplier correction. -/
@[expose] noncomputable def deterministicObjectiveBound
    (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  Localization.objectiveBound (initialPotentialBound h params) params.rho params.multiplierBound

/-- The deterministic objective threshold has its defining explicit formula. -/
theorem deterministicObjectiveBound_def
    (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    deterministicObjectiveBound h params =
      initialPotentialBound h params +
        params.multiplierBound ^ 2 / (2 * params.rho) :=
  Localization.objectiveBound_def (initialPotentialBound h params) params.rho params.multiplierBound

/-- The deterministic objective--feasibility localization set. -/
@[expose] def deterministicSublevel (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Localization.sublevel f c (deterministicObjectiveBound h params) params.rho
    params.multiplierBound

/-- Membership in the deterministic localization set is the conjunction of
the objective and feasibility bounds. -/
theorem mem_deterministicSublevel (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ deterministicSublevel h params ↔
      f x ≤ deterministicObjectiveBound h params ∧
        ‖c x‖ ≤ 2 * params.multiplierBound / params.rho :=
  Localization.mem_sublevel f c (deterministicObjectiveBound h params) params.rho
    params.multiplierBound x

/-- The exact-gradient deterministic sublevel, enlarged by the chosen step radius,
lies inside the regularity region. -/
@[expose] def DeterministicRegionCondition (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : Prop :=
  Localization.RegionCondition f c (deterministicObjectiveBound h params) params.delta
    params.rho params.multiplierBound h.region

/-- The deterministic region condition is equivalent to containment of the closed
step-radius thickening of the joint sublevel in the regularity region. -/
theorem deterministicRegionCondition_iff
    (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    DeterministicRegionCondition h params ↔
      Metric.cthickening params.delta (deterministicSublevel h params) ⊆
        h.region :=
  Localization.regionCondition_iff f c (deterministicObjectiveBound h params) params.delta
    params.rho params.multiplierBound h.region

end LALM.Base

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- At a point in the regularity region, bounds on the multipliers through
the current index imply that the outgoing step stays within the step radius. -/
private lemma normStep_le_of_mem_region_of_multiplier_bounds
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hx : run.point k ∈ h.region)
    (hMultiplier : ∀ j ≤ k, ‖run.multiplier j‖ ≤ params.multiplierBound) :
    ‖run.step k‖ ≤ params.delta :=
  run.norm_step_le_of_norm_effectiveMultiplier_le h params.comparisonBound_le k hx
    (run.norm_effectiveMultiplier_le params.norm_multiplier₀_le params.initialResidual_le
      k hMultiplier)

/-- In an admissible prefix, the step-radius bound holds for all completed
steps and the multiplier bound holds through the endpoint. -/
private theorem prefixBounds
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N : ℕ} (hPrefix : run.IsAdmissiblePrefix h N) :
    (∀ k < N, ‖run.step k‖ ≤ params.delta) ∧
      (∀ k ≤ N, ‖run.multiplier k‖ ≤ params.multiplierBound) :=
  run.admissiblePrefix_bounds h params.spec.1.1.le
    params.norm_multiplier₀_le params.initialResidual_le
    params.comparisonBound_le params.parameterBound_le N hPrefix

section

variable (h : EqualityConstrained.Regularity f c)
variable (params : _root_.LALM.Parameters h x₀ multiplier₀)
variable (h_region : Base.DeterministicRegionCondition h params)
variable (run : Run f c params.rho params.beta x₀ multiplier₀)

/-- Every positive Lyapunov value in an admissible
finite prefix is bounded by the deterministic initial potential. -/
private lemma lyapunov_le_initialPotentialBound_of_prefix
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (hPrefix : run.IsAdmissiblePrefix h N)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ N) :
    run.baseLyapunov h params k ≤ Base.initialPotentialBound h params := by
  have hOneLeN : 1 ≤ N := hk_pos.trans hk_le
  have hsegment :=
    (run.isAdmissiblePrefix_iff h N).1 hPrefix 0 (by omega)
  have hbounds := prefixBounds h params run hPrefix
  have hstep := hbounds.1 0 (by omega)
  have hmultiplierZero := hbounds.2 0 (by omega)
  have hmultiplierOne := hbounds.2 1 hOneLeN
  -- The mean-value bound controls the first objective increment by `G Δ`.
  have hobjectiveIncrement :
      ‖f (run.point 1) - f (run.point 0)‖ ≤
        h.gradientBound * ‖run.point 1 - run.point 0‖ := by
    apply (convex_segment (run.point 0) (run.point 1)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ)
    · intro u hu
      exact h.differentiableAt_objective (hsegment hu)
    · intro u hu
      simpa only [← toDual_gradient, LinearIsometryEquiv.norm_map] using
        h.norm_gradient_le u (hsegment hu)
    · exact left_mem_segment ℝ (run.point 0) (run.point 1)
    · exact right_mem_segment ℝ (run.point 0) (run.point 1)
  have hdisplacement : ‖run.point 1 - run.point 0‖ = ‖run.step 0‖ := by
    rw [run.point_succ 0, add_sub_cancel_left]
  have hsignedObjective :
      f (run.point 1) - f (run.point 0) ≤
        ‖f (run.point 1) - f (run.point 0)‖ := by
    simpa only [Real.norm_eq_abs] using
      le_abs_self (f (run.point 1) - f (run.point 0))
  have hobjective :
      f (run.point 1) ≤ f x₀ + h.gradientBound * params.delta := by
    have hgradientStep :
        (h.gradientBound : ℝ) * ‖run.step 0‖ ≤
          h.gradientBound * params.delta :=
      mul_le_mul_of_nonneg_left hstep (NNReal.coe_nonneg h.gradientBound)
    rw [hdisplacement] at hobjectiveIncrement
    rw [run.point_zero] at hsignedObjective hobjectiveIncrement
    linarith
  -- The multiplier update bounds the scaled first residual by `2 Λ`.
  have hresidualIdentity :
      (params.rho : ℝ) • c (run.point 1) =
        run.multiplier 1 - run.multiplier 0 := by
    rw [run.multiplier_succ 0]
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
          ‖run.multiplier 1‖ * ‖c (run.point 1)‖ :=
        real_inner_le_norm _ _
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
  -- The nonnegative correction is bounded by its value at the step radius.
  have hconstantNonneg :
      0 ≤ _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [_root_.LALM.multiplierPrimalConstant_def]
    positivity
  have hstepSq : ‖run.step 0‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have hcorrection :
      (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step 0‖ ^ 2 ≤
        (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 :=
    mul_le_mul_of_nonneg_left hstepSq
      (div_nonneg hconstantNonneg run.rho_pos.le)
  have hbase :
      run.baseLyapunov h params 1 ≤ Base.initialPotentialBound h params := by
    rw [run.baseLyapunov_def, augmentedLagrangian_def, Base.initialPotentialBound_def]
    norm_num only [Nat.reduceSub]
    linarith
  -- Lyapunov descent propagates the initial bound across the rest of the prefix.
  revert hk_le
  induction k, hk_pos using Nat.le_induction with
  | base =>
      intro hk_le
      exact hbase
  | succ k hk_pos hprevious =>
      intro hkNextLe
      have hklt : k < N := by omega
      have hdescent := run.baseLyapunovDescent h params hPrefix hk_pos hklt
      have hdropNonneg :
          0 ≤ (params.beta / 4) * ‖run.step k‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hpreviousBound := hprevious (by omega)
      linarith

/-- Every point in an admissible finite prefix obeys
the deterministic objective bound. -/
private lemma objective_le_deterministicBound_of_prefix
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (hPrefix : run.IsAdmissiblePrefix h N) (hk : k ≤ N) :
    f (run.point k) ≤ Base.deterministicObjectiveBound h params := by
  have hconstantNonneg :
      0 ≤ _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [_root_.LALM.multiplierPrimalConstant_def]
    positivity
  by_cases hkzero : k = 0
  · -- At index zero every added term in the deterministic bound is nonnegative.
    subst k
    rw [run.point_zero, Base.deterministicObjectiveBound_def, Base.initialPotentialBound_def]
    have hgradientTerm :
        0 ≤ (h.gradientBound : ℝ) * params.delta := by positivity
    have hresidualTerm :
        0 ≤ 4 * (params.multiplierBound : ℝ) ^ 2 / params.rho := by positivity
    have hcorrectionTerm :
        0 ≤ (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * (params.delta : ℝ) ^ 2 :=
      mul_nonneg (div_nonneg hconstantNonneg run.rho_pos.le) (sq_nonneg _)
    have hmultiplierTerm :
        0 ≤ (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) := by positivity
    linarith
  · -- Complete the square in the augmented Lagrangian at a positive index.
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hkzero
    have hphi :=
      lyapunov_le_initialPotentialBound_of_prefix h params run hPrefix hk_pos hk
    have hmultiplier := (prefixBounds h params run hPrefix).2 _ hk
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
              (params.rho : ℝ)⁻¹ * ‖run.multiplier k‖ ^ 2) / 2 := hyoungDivided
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
        0 ≤ (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) * ‖run.step (k - 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg hconstantNonneg run.rho_pos.le) (sq_nonneg _)
    rw [run.baseLyapunov_def, augmentedLagrangian_def] at hphi
    rw [Base.deterministicObjectiveBound_def]
    linarith

/-- Every point in an admissible deterministic
prefix satisfies the feasibility bound used by the localization set. -/
private lemma constraintNorm_le_localizationBound_of_prefix
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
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
    have hbounds := (prefixBounds h params run hPrefix).2
    have hprevious := hbounds j hj
    have hcurrent := hbounds (j + 1) hk
    have hresidualIdentity :
        (params.rho : ℝ) • c (run.point (j + 1)) =
          run.multiplier (j + 1) - run.multiplier j := by
      rw [run.multiplier_succ j]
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

/-- A deterministic-sublevel point with a bounded
outgoing step has its whole outgoing segment in the regularity region. -/
private lemma segment_subset_region_of_point_mem_sublevel
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hx : run.point k ∈ Base.deterministicSublevel h params)
    (hstep : ‖run.step k‖ ≤ params.delta) :
    segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region := by
  have hstepDistance :
      dist (run.point k) (run.point (k + 1)) ≤ params.delta := by
    calc
      dist (run.point k) (run.point (k + 1)) =
          dist (run.point (k + 1)) (run.point k) := dist_comm _ _
      _ = ‖run.step k‖ := by
        rw [run.point_succ, dist_eq_norm, add_sub_cancel_left]
      _ ≤ params.delta := hstep
  -- Every segment point lies in the closed thickening around its left endpoint.
  intro y hy
  apply (Base.deterministicRegionCondition_iff h params).1 h_region
  apply Metric.mem_cthickening_of_dist_le y (run.point k) params.delta
    (Base.deterministicSublevel h params) hx
  exact (Metric.mem_closedBall.mp
    (segment_subset_closedBall_left (run.point k) (run.point (k + 1)) hy)).trans
    hstepDistance

include h_region

/-- The deterministic NR-LALM run is globally admissible under the deterministic
region condition. -/
theorem baseAdmissible : run.IsAdmissible h := by
  -- Build global admissibility by extending one controlled finite prefix at a time.
  apply (run.isAdmissible_iff_allPrefixes h).2
  intro N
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
        -- The prefix invariant places the current point in the deterministic sublevel.
        have hobjective :=
          objective_le_deterministicBound_of_prefix h params run hPrefix
            (Nat.le_refl N)
        have hconstraint :=
          constraintNorm_le_localizationBound_of_prefix h params run hPrefix
            (Nat.le_refl N)
        have hsublevel : run.point N ∈ Base.deterministicSublevel h params :=
          (Base.mem_deterministicSublevel h params (run.point N)).2
            ⟨hobjective, hconstraint⟩
        have hxRegion : run.point N ∈ h.region := by
          apply (Base.deterministicRegionCondition_iff h params).1 h_region
          exact Metric.self_subset_cthickening
            (Base.deterministicSublevel h params) hsublevel
        -- Past multiplier bounds give the non-circular bound on the new step.
        have hMultiplier :
            ∀ j ≤ N, ‖run.multiplier j‖ ≤ params.multiplierBound :=
          (prefixBounds h params run hPrefix).2
        have hstep :=
          normStep_le_of_mem_region_of_multiplier_bounds h params run N
            hxRegion hMultiplier
        exact segment_subset_region_of_point_mem_sublevel h params h_region run N
          hsublevel hstep

/-- Every finite prefix of the deterministic run is admissible under the
deterministic region condition. -/
theorem baseAllPrefixesAdmissible (N : ℕ) : run.IsAdmissiblePrefix h N :=
  (baseAdmissible h params h_region run).prefix N

/-- Every step of the deterministic run satisfies
the uniform bound `‖run.step k‖ ≤ params.delta`. -/
theorem baseNormStep_le (k : ℕ) : ‖run.step k‖ ≤ params.delta := by
  -- Apply the finite-prefix step estimate to the prefix ending after step `k`.
  exact (prefixBounds h params run
    (baseAllPrefixesAdmissible h params h_region run (k + 1))).1 k (Nat.lt_succ_self k)

/-- Every multiplier of the deterministic run has norm at most `params.multiplierBound`. -/
theorem baseNormMultiplier_le (k : ℕ) :
    ‖run.multiplier k‖ ≤ params.multiplierBound := by
  -- The prefix ending at `k` already contains the required multiplier bound.
  exact (prefixBounds h params run
    (baseAllPrefixesAdmissible h params h_region run k)).2 k (Nat.le_refl k)

/-- Every objective value along the deterministic run is at
most the deterministic objective threshold. -/
theorem baseObjective_le_deterministicBound (k : ℕ) :
    f (run.point k) ≤ Base.deterministicObjectiveBound h params := by
  -- Specialize the prefix objective invariant to its right endpoint.
  exact objective_le_deterministicBound_of_prefix h params run
    (baseAllPrefixesAdmissible h params h_region run k) (Nat.le_refl k)

/-- Every generated primal point satisfies the deterministic localization
feasibility bound. -/
theorem baseConstraintNorm_le_localizationBound (k : ℕ) :
    ‖c (run.point k)‖ ≤ 2 * params.multiplierBound / params.rho := by
  exact constraintNorm_le_localizationBound_of_prefix h params run
    (baseAllPrefixesAdmissible h params h_region run k) (Nat.le_refl k)

/-- Every generated primal point belongs to the deterministic
objective--feasibility localization set. -/
theorem basePoint_mem_deterministicSublevel (k : ℕ) :
    run.point k ∈ Base.deterministicSublevel h params :=
  (Base.mem_deterministicSublevel h params (run.point k)).2
    ⟨baseObjective_le_deterministicBound h params h_region run k,
      baseConstraintNorm_le_localizationBound h params h_region run k⟩

/-- Every positive-index Lyapunov value of the deterministic run is at
most the initial potential bound. -/
theorem baseLyapunov_le_initialPotentialBound (k : ℕ) (hk : 1 ≤ k) :
    run.baseLyapunov h params k ≤ Base.initialPotentialBound h params := by
  -- Specialize the prefix Lyapunov invariant to the positive endpoint `k`.
  exact lyapunov_le_initialPotentialBound_of_prefix h params run
    (baseAllPrefixesAdmissible h params h_region run k) hk (Nat.le_refl k)

end

end LALM.Run

end
