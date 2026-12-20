/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALMOmegaLimit
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
import ReasLib.Analysis.KurdykaLojasiewicz.Rates
import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PALM rates under a power Kurdyka–Łojasiewicz inequality

A convergent PALM run with a power Kurdyka–Łojasiewicz witness at its
limit satisfies distance bounds governed by the exponent `θ`. The
iterates reach the limit in finitely many steps for `θ = 0` and
converge geometrically for `0 < θ ≤ 1 / 2`. For `1 / 2 < θ < 1`
the distance at positive indices is bounded by a constant times
`k ^ (-((1 - θ) / (2 * θ - 1)))`.
-/

public section

open Filter Set KurdykaLojasiewicz
open scoped NNReal Topology

namespace PALM

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
  (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun point : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      H point.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z)

variable {limit : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hTendsto : Filter.Tendsto z Filter.atTop (𝓝 limit))
  {c θ : ℝ} (hc : 0 < c)
  (hPowerKL : AtWith (WithBot.some ∘ objective f g H ∘ WithLp.ofLp) (WithLp.toLp 2 limit)
    (fun s ↦ c * Real.rpow s (1 - θ)))

/-- The derivative of the power potential at a positive gap. -/
private lemma deriv_power_potential {c θ s : ℝ} (hs : 0 < s) :
    deriv (fun t ↦ c * t ^ (1 - θ)) s = c * (1 - θ) / s ^ θ := by
  -- Write the negative power as an inverse so the KL inequality can be cleared directly.
  have h := (@Real.hasDerivAt_rpow_const s (1 - θ) (Or.inl hs.ne')).const_mul c
  have he : 1 - θ - 1 = -θ := by ring
  rw [h.deriv, he, Real.rpow_neg hs.le, div_eq_mul_inv, mul_assoc]

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hTendsto hc hPowerKL in
/-- A convergent PALM run has a nonnegative vanishing gap,
with sufficient decrease and a lagged bound on its power. -/
private lemma exists_power_gap_estimates (hθ : θ < 1) :
    ∃ (r : ℕ → ℝ) (a B : ℝ), 0 < a ∧ 0 < B ∧ (∀ j, 0 ≤ r j) ∧
      Tendsto r atTop (𝓝 0) ∧
      (∀ j, a * dist (WithLp.toLp 2 (z (j + 1))) (WithLp.toLp 2 (z (j + 2))) ^ 2 ≤
        r j - r (j + 1)) ∧
      (∀ᶠ j in atTop, 0 < r (j + 1) → r (j + 1) ^ θ ≤
        B * dist (WithLp.toLp 2 (z (j + 1))) (WithLp.toLp 2 (z (j + 2)))) := by
  let F : WithLp 2 _ → EReal := WithBot.some ∘ objective f g H ∘ WithLp.ofLp
  let w j := WithLp.toLp 2 (z (j + 1))
  let e j := (F (w j)).toReal
  let e₀ := (F (WithLp.toLp 2 limit)).toReal
  let r j := e j - e₀
  have hEval p : F (WithLp.toLp 2 p) = (WithBot.some (objective f g H p) : EReal) :=
    PALM.lifted_objective_apply p
  have hCenter : objective f g H limit < ⊤ :=
    WithBot.coe_lt_coe.mp ((hEval limit).symm ▸ hPowerKL.2.1)
  -- Identify the real limiting energy at the convergent run's cluster point.
  have hOmega : limit ∈ omegaLimit atTop (fun k (_ : Unit) ↦ z k) {()} :=
    (mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun k (_ : Unit) ↦ z k) () limit).mpr
      hTendsto.mapClusterPt
  have hEnergyLimit : Tendsto e atTop (𝓝 e₀) := by
    simpa only [e, e₀, w, hEval] using
      PALM.tendsto_real_energy_at_omegaLimit hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
        hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hOmega hCenter
  obtain ⟨b, hb, hResidual⟩ := PALM.exists_limiting_subgradient_norm_bound hfProper hfLsc hgProper
    hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂
    hRun (Metric.isBounded_range_of_tendsto z hTendsto)
  obtain ⟨loX, _, hLoX, hX⟩ := hModuliX
  obtain ⟨loY, _, hLoY, hY⟩ := hModuliY
  let a := min ((γ₁ - 1) * (loX : ℝ)) ((γ₂ - 1) * (loY : ℝ)) / 2
  have ha : 0 < a := half_pos (lt_min
    (mul_pos (sub_pos.mpr hγ₁) (NNReal.coe_pos.mpr hLoX))
    (mul_pos (sub_pos.mpr hγ₂) (NNReal.coe_pos.mpr hLoY)))
  have hBot j : F (w j) ≠ ⊥ := WithBot.coe_ne_bot
  have hTop j : F (w j) < ⊤ := by
    simp only [w, hEval]
    exact WithBot.coe_lt_coe.mpr (objective_lt_top_succ hfProper hgProper hRun j)
  have hEnergy j : (e j : WithTop ℝ) = objective f g H (z (j + 1)) :=
    WithBot.coe_inj.mp ((EReal.coe_toReal (hTop j).ne (hBot j)).trans (hEval _))
  have hDist j : dist (w j) (w (j + 1)) = ‖WithLp.toLp 2 (z (j + 2) - z (j + 1))‖ := by
    rw [dist_comm, dist_eq_norm, WithLp.toLp_sub]
  -- Reflect descent between finite values and subtract the common reference energy.
  have hDrop j : a * dist (w j) (w (j + 1)) ^ 2 ≤ e j - e (j + 1) := by
    rw [hDist]
    apply le_sub_iff_add_le.mpr
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, hEnergy (j + 1), hEnergy j]
    exact sufficientDecrease hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
      hSliceX hSliceY hLoX hLoY hX hY hJoint hγ₁ hγ₂ hRun (j + 1)
  have hAnti : Antitone e := antitone_nat_of_succ_le fun j ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hDrop j))
  have hr j : 0 ≤ r j := sub_nonneg.mpr
    (le_of_tendsto hEnergyLimit ((eventually_ge_atTop j).mono fun _ hj ↦ hAnti hj))
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, sub_self] using hEnergyLimit.sub_const e₀
  let B := c * (1 - θ) * (b + 1)
  have hC : 0 < c * (1 - θ) := mul_pos hc (sub_pos.mpr hθ)
  have hbOne : 0 < b + 1 := add_pos_of_nonneg_of_pos hb zero_lt_one
  refine ⟨r, a, B, ha, mul_pos hC hbOne, hr, hrLim, ?_, ?_⟩
  · intro j
    simpa only [r, sub_sub_sub_cancel_right] using hDrop j
  -- Enter the fixed KL window at the endpoint of each step and use its residual.
  obtain ⟨η, U, hη, hU, _, hKL⟩ := hPowerKL.exists_neighborhood
  have hw : Tendsto (fun j ↦ w (j + 1)) atTop (𝓝 (WithLp.toLp 2 limit)) :=
    (((WithLp.prod_continuous_toLp 2 _ _).tendsto limit).comp
      (hTendsto.comp (tendsto_add_atTop_nat 1))).comp (tendsto_add_atTop_nat 1)
  have hLiftGap : Tendsto (fun j ↦ (r (j + 1) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp (hrLim.comp (tendsto_add_atTop_nat 1))
  have hSmall : ∀ᶠ j in atTop, (r (j + 1) : EReal) < η :=
    hLiftGap.eventually_lt_const (EReal.coe_zero.symm ▸ hη)
  filter_upwards [hw.eventually_mem hU, hSmall] with j hjU hjη hj
  obtain ⟨_, hv, hvNorm⟩ := hResidual (j + 1)
  rw [← hDist j] at hvNorm
  have hp := Real.rpow_pos_of_pos hj θ
  have hDeriv : 0 ≤ deriv (fun t ↦ c * t ^ (1 - θ)) (r (j + 1)) := by
    rw [deriv_power_potential hj]
    exact (div_pos hC hp).le
  have hReal := KurdykaLojasiewicz.one_le_mul_of_kl_of_mem hv hvNorm hDeriv
    (hKL (w (j + 1)) hjU (hBot _) (hTop _) hj hjη)
  rw [deriv_power_potential hj, div_mul_eq_mul_div, le_div_iff₀ hp, one_mul] at hReal
  refine hReal.trans ?_
  dsimp only [B]
  nlinarith only [mul_nonneg hC.le (dist_nonneg : 0 ≤ dist (w j) (w (j + 1)))]

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hTendsto hc hPowerKL

/-- When `θ = 0`, the convergent PALM run with a power KL witness at its limit reaches that limit
in finitely many steps and stays there. -/
theorem eventually_eq_limit_of_power_kl (hθ : θ = 0) :
    Filter.EventuallyEq Filter.atTop z (fun _ ↦ limit) := by
  obtain ⟨r, a, B, ha, hB, hr, hrLim, hDrop, hLag⟩ :=
    exists_power_gap_estimates hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
      hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hTendsto hc hPowerKL
      (hθ.symm ▸ zero_lt_one)
  let w j := WithLp.toLp 2 (z (j + 1))
  have hw : Tendsto w atTop (𝓝 (WithLp.toLp 2 limit)) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto limit).comp
      (hTendsto.comp (tendsto_add_atTop_nat 1))
  have hEq := KurdykaLojasiewicz.eventually_eq_of_zero_power_gap hw ha hB hr hrLim hDrop hLag hθ
  obtain ⟨K, hK⟩ := eventually_atTop.mp hEq
  refine eventually_atTop.mpr ⟨K + 1, fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ j => exact congrArg WithLp.ofLp (hK j (Nat.le_of_succ_le_succ hk))

/-- For `0 < θ ≤ 1 / 2`, the distance to the limit decays geometrically. -/
theorem geometric_rate_of_power_kl (hθ : θ ∈ Set.Ioc 0 (1 / 2)) :
    ∃ ω τ : ℝ, 0 < ω ∧ τ ∈ Set.Ico 0 1 ∧
      ∀ k : ℕ, ‖WithLp.toLp 2 (z k - limit)‖ ≤ ω * τ ^ k := by
  have hHalfLt : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  have hθ' : θ ∈ Ico 0 1 := ⟨hθ.1.le, hθ.2.trans_lt hHalfLt⟩
  obtain ⟨r, a, B, ha, hB, hr, hrLim, hDrop, hLag⟩ :=
    exists_power_gap_estimates hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
      hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hTendsto hc hPowerKL hθ'.2
  let w j := WithLp.toLp 2 (z (j + 1))
  let p := WithLp.toLp 2 limit
  have hw : Tendsto w atTop (𝓝 p) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto limit).comp
      (hTendsto.comp (tendsto_add_atTop_nat 1))
  obtain ⟨C, τ, hC, hτ, hτ1, hRate⟩ :=
    KurdykaLojasiewicz.geometric_rate_of_power_gap hw ha hB hr hrLim hDrop hLag hθ
  let ω := max (C / τ) ‖WithLp.toLp 2 (z 0 - limit)‖
  refine ⟨ω, τ, (div_pos hC hτ).trans_le (le_max_left _ _), ⟨hτ.le, hτ1⟩, ?_⟩
  intro k
  cases k with
  | zero => simpa only [pow_zero, mul_one] using (le_max_right (C / τ) _)
  | succ j =>
    have h := hRate j
    change dist (WithLp.toLp 2 (z (j + 1))) (WithLp.toLp 2 limit) ≤ C * τ ^ j at h
    rw [dist_eq_norm, ← WithLp.toLp_sub] at h
    calc
      ‖WithLp.toLp 2 (z (j + 1) - limit)‖ ≤ C * τ ^ j := h
      _ = (C / τ) * τ ^ (j + 1) := by
        rw [pow_succ, mul_comm (τ ^ j) τ, ← mul_assoc, div_mul_cancel₀ _ hτ.ne']
      _ ≤ ω * τ ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ.le _)

/-- For `1 / 2 < θ < 1`, the distance to the limit at positive indices
is bounded by a constant times `Real.rpow k (-((1 - θ) / (2 * θ - 1)))`. -/
theorem polynomial_rate_of_power_kl (hθ : θ ∈ Set.Ioo (1 / 2) 1) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ k : ℕ, 0 < k →
      ‖WithLp.toLp 2 (z k - limit)‖ ≤
        ω * Real.rpow (k : ℝ) (-((1 - θ) / (2 * θ - 1))) := by
  have hθ' : θ ∈ Ico 0 1 := ⟨(half_pos zero_lt_one).le.trans hθ.1.le, hθ.2⟩
  obtain ⟨r, a, B, ha, hB, hr, hrLim, hDrop, hLag⟩ :=
    exists_power_gap_estimates hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
      hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hTendsto hc hPowerKL hθ'.2
  let w j := WithLp.toLp 2 (z (j + 1))
  have hw : Tendsto w atTop (𝓝 (WithLp.toLp 2 limit)) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto limit).comp
      (hTendsto.comp (tendsto_add_atTop_nat 1))
  obtain ⟨C, hC, hRate⟩ :=
    KurdykaLojasiewicz.polynomial_rate_of_power_gap hw ha hB hr hrLim hDrop hLag hθ
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ j =>
    have h := hRate j
    change dist (WithLp.toLp 2 (z (j + 1))) (WithLp.toLp 2 limit) ≤
      C * Real.rpow ((j + 1 : ℕ) : ℝ) (-((1 - θ) / (2 * θ - 1))) at h
    simpa only [dist_eq_norm, WithLp.toLp_sub] using h

end PALM
