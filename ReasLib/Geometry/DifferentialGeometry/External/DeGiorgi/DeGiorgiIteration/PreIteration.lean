/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
-- Modified 2026-08-20: made square and energy-coefficient comparisons explicit
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.DeGiorgiIteration.Energy

/-!
# De Giorgi Iteration: Pre-Iteration

This module contains the PDE-facing pre-iteration stage that sits between the
energy estimates and the recurrence / Linfty assembly.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal

namespace DeGiorgi

section PreiterationPDE

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

omit [NeZero d] in
private lemma exists_fderiv_bound_of_contDiff_hasCompactSupport
    {η : E → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_comp : HasCompactSupport η) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ Cη := by
  obtain ⟨Cη, hCη⟩ :=
    (hη_comp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
  refine ⟨max Cη 0, le_max_right _ _, ?_⟩
  intro x
  exact le_trans (hCη x) (le_max_left _ _)

/-- PDE-facing De Giorgi pre-iteration wrapper on concentric balls.

This theorem packages the bookkeeping step that combines:

- a localized De Giorgi energy estimate at level `θ`,
- a Sobolev/Hölder interpolation input for level `λ`,
- and the Chebyshev bound already proved in this chapter.

The local Sobolev/Hölder interpolation theorem is kept as an explicit
hypothesis `hsob`; it can be discharged by a dedicated local Sobolev theorem
without changing the statement itself. -/
theorem deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob * (∫ x in Metric.ball x₀ r, ‖hwθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hθ_int :
      Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwθ.memLp.integrable_sq
  have hIθ_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  have henergy :
      ∫ x in Metric.ball x₀ r, ‖hwθ.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    simpa using
      deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
        A hr hrs hsub hu hwθ hη hη_nonneg hη_eq_one hη_bound hCη
        hη_grad_bound hη_sub_ball
  exact
    deGiorgi_preiter_of_energy
      (μ := volume.restrict (Metric.ball x₀ s))
      hd hθl hCsob
      (by
        have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
        have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
        nlinarith)
      hIθ_nonneg hθ_int
      hsob henergy
      (by rfl)

theorem deGiorgi_preiter_of_ballSobolev_on_concentricBalls
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob *
          (∫ x in Metric.ball x₀ r,
            ‖(hu.posPartSubOnBall θ).weakGrad x‖ ^ 2
              ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  exact deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_ballPosPart
    hd A hr hrs hθl hCsob hsub hu (hu.posPartSubOnBall θ)
    hη hη_nonneg hη_eq_one hη_bound hCη hη_grad_bound hη_sub_ball hsob

theorem deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallTheta :
      HasW1pApproximation (Metric.ball x₀ s) (fun x => u x - θ) hu.weakGrad 2)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob *
          (∫ x in Metric.ball x₀ r,
            ‖(positivePartSubMemW1pWitnessOnBall hs hu θ happroxBallTheta).weakGrad x‖ ^ 2
              ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  exact deGiorgi_preiter_of_ballSobolev_on_concentricBalls
    hd A hr hrs hθl hCsob hsub hu hη hη_nonneg hη_eq_one hη_bound hCη hη_grad_bound hη_sub_ball hsob

/-- A Sobolev estimate for any zero-boundary function that agrees with the
lower truncation on the smaller set. The higher superlevel set may be
nonmeasurable for a particular representative. -/
theorem MemW01p.integral_positivePartSub_sq_le_of_eqOn
    {Ω B : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 2 < (d : ℝ)) (hΩ : IsOpen Ω) (hB : MeasurableSet B) (hsub : B ⊆ Ω)
    {u v : E → ℝ} {θ lam : ℝ} (hu : MemW1pWitness 2 u Ω) (hv : MemW01p 2 v Ω)
    (w : MemW1pWitness 2 v Ω) (hl : θ ≤ lam) (he : Set.EqOn v (positivePartSub u θ) B) :
    (∫ x in B, |positivePartSub u lam x| ^ 2) ≤
      (CGns d 2) ^ 2 * (∫ x in Ω, ‖w.weakGrad x‖ ^ 2) *
        ((volume.restrict Ω).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  let μ := volume.restrict Ω
  let S := {x | lam < u x}
  let T := toMeasurable μ S
  let g := fun x => |v x| ^ 2
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have hi : Integrable g μ := by simpa [g, μ] using w.memLp.integrable_sq
  have hit : IntegrableOn (T.indicator g) Ω := hi.indicator ht
  have hb : IntegrableOn (fun x => |positivePartSub u lam x| ^ 2) B := by
    refine IntegrableOn.mono_set ?_ hsub
    simpa [IntegrableOn] using (hu.posPartSub hΩ (by norm_num) lam).memLp.integrable_sq
  have hn (x) : 0 ≤ T.indicator g x := by
    by_cases hx : x ∈ T <;> simp [hx, g, sq_nonneg]
  have heq : μ.real T = μ.real S := congrArg ENNReal.toReal (measure_toMeasurable (μ := μ) S)
  calc
    _ ≤ ∫ x in B, T.indicator g x := by
      refine setIntegral_mono_on hb (hit.mono_set hsub) hB (fun x hx => ?_)
      by_cases h : lam < u x
      · have hm : x ∈ T := subset_toMeasurable μ S h
        rw [Set.indicator_of_mem hm]
        dsimp [g]
        rw [he hx, abs_of_nonneg positivePartSub_nonneg, abs_of_nonneg positivePartSub_nonneg]
        unfold positivePartSub
        gcongr
      · have hz : positivePartSub u lam x = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
        simpa only [hz, abs_zero, zero_pow (by decide : 2 ≠ 0)] using hn x
    _ ≤ ∫ x in Ω, T.indicator g x :=
      setIntegral_mono_set hit (ae_of_all _ hn) (ae_of_all _ hsub)
    _ = ∫ x in T, |v x| ^ 2 ∂μ := integral_indicator ht
    _ ≤ _ := by
      have h := hv.integral_sq_le_on_set hΩ hd w (measure_ne_top μ T)
      rw [heq] at h
      exact h

/-- Sobolev and Hölder on two concentric balls. -/
@[deprecated_arg hr _hr (since := "2026-12-16")]
theorem deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (_hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (CGns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball hη_sub_ball
  obtain ⟨Cη, hCη, hη_grad_bound⟩ :=
    exists_fderiv_bound_of_contDiff_hasCompactSupport hη hη_comp
  have hvW01 :
      MemW01p 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s) :=
    deGiorgiCutoffTest_memW01p_of_truncWitness
      isOpen_ball hwθ hη (by norm_num) hCη hη_bound hη_grad_bound hη_comp hη_sub_ball
  let w := deGiorgiCutoffTestWitnessWeighted isOpen_ball hwθ hη (by norm_num)
    hCη hη_bound hη_grad_bound
  refine ⟨w, hvW01.integral_positivePartSub_sq_le_of_eqOn hd isOpen_ball measurableSet_ball
    (Metric.ball_subset_ball hrs.le) hu w hθl.le (fun x hx => ?_)⟩
  simp [deGiorgiCutoffTestGeneral, hη_eq_one x hx]

theorem deGiorgi_cutoffSobolev_on_concentricBalls
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (CGns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  exact deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart hd hr hrs hu
    (hu.posPartSubOnBall θ) hθl hη _hη_nonneg hη_eq_one hη_bound hη_sub_ball

@[deprecated_arg hs _hs (since := "2026-12-16"),
  deprecated_arg happroxBallTheta _happroxBallTheta (since := "2026-12-16")]
theorem deGiorgi_cutoffSobolev_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (_hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (_happroxBallTheta :
      HasW1pApproximation (Metric.ball x₀ s) (fun x => u x - θ) hu.weakGrad 2)
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (CGns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
  exact deGiorgi_cutoffSobolev_on_concentricBalls hd hr hrs hu
    hθl hη _hη_nonneg hη_eq_one hη_bound hη_sub_ball

omit [NeZero d] in
lemma deGiorgi_cutoff_gradient_bound_of_weighted
    {u η : E → ℝ} {x₀ : E} {s k Cη Cw : ℝ}
    (hCw : 0 ≤ Cw)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        4 * Cw *
          ∫ x in Metric.ball x₀ s,
            ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume) :
    let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
      deGiorgiCutoffTestWitnessWeighted
        isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
      (8 * (Cw + 1) * Cη ^ 2) *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
  dsimp
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
    deGiorgiCutoffTestWitnessWeighted
      isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
  have hhwφ_int :
      Integrable (fun x => ‖hwφ.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwφ.weakGrad_norm_memLp.integrable_sq
  have htrunc_sq_int :
      Integrable (fun x => ‖hw_trunc.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hw_trunc.weakGrad_norm_memLp.integrable_sq
  have hpos_sq_int :
      Integrable (fun x => |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hw_trunc.memLp.integrable_sq
  have hweighted_int :
      Integrable (fun x => η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    refine Integrable.mono' htrunc_sq_int ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          htrunc_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hηx_nonneg : 0 ≤ η x := hη_nonneg x
      have hηx_le_one : η x ≤ 1 := by
        simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
      have hηx_sq_le_one : η x ^ 2 ≤ 1 := by nlinarith
      have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hprod_nonneg : 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hle : η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by
        nlinarith
      simpa [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg, abs_of_nonneg hgw_nonneg] using hle
  have hgrad_term_int :
      Integrable (fun x => ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    refine Integrable.mono' (hpos_sq_int.const_mul (Cη ^ 2)) ?_ ?_
    · exact
        ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow
          2).aemeasurable).mul
          hpos_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
        exact sq_le_sq.mpr (by
          simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
      have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
      have hterm_nonneg :
          0 ≤ ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 := by positivity
      have hle :
          ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ≤
            Cη ^ 2 * |positivePartSub u k x| ^ 2 :=
        mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hgrad_term_bound :
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume ≤
        Cη ^ 2 * ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
    calc
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume
          ≤ ∫ x in Metric.ball x₀ s, Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
            refine integral_mono_ae hgrad_term_int (hpos_sq_int.const_mul (Cη ^ 2)) ?_
            refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
            filter_upwards with x hx
            have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
              exact sq_le_sq.mpr (by
                simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
            have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      _ = Cη ^ 2 * ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_const_mul]
  have hpointwise :
      ∀ x,
        ‖hwφ.weakGrad x‖ ^ 2 ≤
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
    intro x
    let a : E := η x ^ 2 • hw_trunc.weakGrad x
    let b : E := (2 * η x * positivePartSub u k x) • deGiorgiFderivVec η x
    have hdecomp : hwφ.weakGrad x = a + b := by
      simp [hwφ, a, b, deGiorgiCutoffTestWitnessWeighted_grad]
    have hnorm_sq :
        ‖hwφ.weakGrad x‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [hdecomp]
      calc
        ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
          exact sq_le_sq.mpr (by
            have hsum_nonneg : 0 ≤ ‖a‖ + ‖b‖ := by positivity
            simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hsum_nonneg] using norm_add_le a b)
        _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hηx_nonneg : 0 ≤ η x := hη_nonneg x
    have hηx_le_one : η x ≤ 1 := by
      simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
    have hηx_sq_le_one : η x ^ 2 ≤ 1 := by nlinarith
    have htrunc_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
    have ha_sq :
        ‖a‖ ^ 2 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
      calc
        ‖a‖ ^ 2 = (η x ^ 2) ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
          dsimp [a]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (η x))]
          ring
        _ ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
          have hη_four_le : (η x ^ 2) ^ 2 ≤ η x ^ 2 := by nlinarith
          have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right hη_four_le hgw_nonneg
    have hb_sq :
        ‖b‖ ^ 2 ≤ 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
      calc
        ‖b‖ ^ 2
            = (2 * η x * positivePartSub u k x) ^ 2 * ‖deGiorgiFderivVec η x‖ ^ 2 := by
                dsimp [b]
                rw [norm_smul, Real.norm_eq_abs]
                have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by positivity
                rw [abs_of_nonneg hcoeff_nonneg]
                ring
        _ ≤ (2 * η x * positivePartSub u k x) ^ 2 * Cη ^ 2 := by
              have hnorm_sq_le : ‖deGiorgiFderivVec η x‖ ^ 2 ≤ Cη ^ 2 := by
                rw [deGiorgi_norm_fderivVec_eq_norm_fderiv]
                exact sq_le_sq.mpr (by
                  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
              have hcoeff_nonneg : 0 ≤ (2 * η x * positivePartSub u k x) ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_left hnorm_sq_le hcoeff_nonneg
        _ ≤ 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
              have hcoeff_le :
                  (2 * η x * positivePartSub u k x) ^ 2 ≤ 4 * (positivePartSub u k x) ^ 2 := by
                nlinarith
              have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
              calc
                (2 * η x * positivePartSub u k x) ^ 2 * Cη ^ 2
                    ≤ (4 * (positivePartSub u k x) ^ 2) * Cη ^ 2 :=
                      mul_le_mul_of_nonneg_right hcoeff_le hCη_sq_nonneg
                _ = 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
                      rw [abs_of_nonneg htrunc_nonneg]
                      ring
    nlinarith
  have hupper_int :
      Integrable
        (fun x =>
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    exact (hweighted_int.const_mul 2).add (hpos_sq_int.const_mul (8 * Cη ^ 2))
  have hmain :
      ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ s,
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
    refine integral_mono_ae hhwφ_int hupper_int ?_
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hx
    exact hpointwise x
  have hweighted' :
      2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        8 * Cw * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
    calc
      2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
          ≤ 2 * (4 * Cw *
              ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2
                ∂volume) := by
                gcongr
      _ = 8 * Cw *
            ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
              ring
      _ ≤ 8 * Cw * (Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume) := by
              gcongr
      _ = 8 * Cw * Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
              ring
  calc
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume
        ≤ ∫ x in Metric.ball x₀ s,
            2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
              8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := hmain
    _ = 2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume +
          8 * Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_add (hweighted_int.const_mul 2) (hpos_sq_int.const_mul (8 * Cη ^ 2))]
            rw [integral_const_mul, integral_const_mul]
    _ ≤ 8 * Cw * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume +
        8 * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            gcongr
    _ = (8 * (Cw + 1) * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            ring

/-- PDE-facing De Giorgi pre-iteration theorem on concentric balls.

This now factors through the explicit cutoff-Sobolev bridge
`deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart` instead of keeping
the local Sobolev argument bundled into one monolithic proof. -/
theorem deGiorgi_preiter_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam Cη : ℝ}
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  have hs : 0 < s := lt_trans hr hrs
  have hd_pos : 0 < (d : ℝ) := by
    linarith
  have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
  have hCenergy_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * Cη ^ 2 := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg hRatio_nonneg zero_le_one))
      (sq_nonneg Cη)
  have hθ_int :
      Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwθ.memLp.integrable_sq
  have hIθ_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s) :=
    deGiorgiCutoffTestWitnessWeighted
      isOpen_ball hwθ hη (by norm_num) hCη hη_bound hη_grad_bound
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have hv0 := deGiorgiCutoffTest_memW01p_of_truncWitness isOpen_ball hwθ hη
    (by norm_num) hCη hη_bound hη_grad_bound
    (hasCompactSupport_of_tsupport_subset_ball hη_sub_ball) hη_sub_ball
  have hsob := hv0.integral_positivePartSub_sq_le_of_eqOn hd isOpen_ball measurableSet_ball
    (Metric.ball_subset_ball hrs.le) hu hwφ hθl.le (fun x hx => by
      simp [deGiorgiCutoffTestGeneral, hη_eq_one x hx])
  have hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hwθ.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A) *
          ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2
            ∂volume := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      caccioppoli_weighted_on_ball_of_ballPosPart
        A hs hsub hu hwθ hη hη_nonneg hη_bound hCη hη_grad_bound hη_sub_ball
  have hgrad_bound_phi :
      ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
        (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    simpa [hwφ] using
      deGiorgi_cutoff_gradient_bound_of_weighted
        (x₀ := x₀) (s := s) (u := u) (η := η) (k := θ)
        (Cη := Cη) (Cw := ellipticityRatio A)
        hRatio_nonneg hwθ hη hη_nonneg hη_bound hCη hη_grad_bound hweighted
  have hpre := deGiorgi_preiter_of_energy
      (μ := volume.restrict (Metric.ball x₀ s))
      (d := d) hd_pos (u := u) (θ := θ) (lam := lam)
      (Ilam := ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume)
      (Iθ := ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume)
      (G := ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume)
      (Csob := (CGns d 2) ^ 2)
      (Cenergy := 8 * (ellipticityRatio A + 1) * Cη ^ 2)
      hθl
      (sq_nonneg _)
      hCenergy_nonneg
      hIθ_nonneg
      hθ_int
      hsob
      hgrad_bound_phi
      (by rfl)
  exact hpre

/-- The pre-iteration estimate uses only the subsolution, its Sobolev
witness and the cutoff. -/
theorem deGiorgi_preiter_on_concentricBalls
    {u η : E → ℝ} {x₀ : E} {r s θ lam Cη : ℝ}
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  exact deGiorgi_preiter_on_concentricBalls_of_ballPosPart hd A hr hrs hsub hu
    (hu.posPartSubOnBall θ) hθl hη hη_nonneg hη_eq_one hη_bound hCη hη_grad_bound hη_sub_ball

@[deprecated_arg hs _hs (since := "2026-12-16"),
  deprecated_arg happroxBallTheta _happroxBallTheta (since := "2026-12-16")]
theorem deGiorgi_preiter_on_concentricBalls_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {r s θ lam Cη : ℝ}
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (_hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (_happroxBallTheta :
      HasW1pApproximation (Metric.ball x₀ s) (fun x => u x - θ) hu.weakGrad 2)
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  exact deGiorgi_preiter_on_concentricBalls hd A hr hrs hsub hu
    hθl hη hη_nonneg hη_eq_one hη_bound hCη hη_grad_bound hη_sub_ball

end PreiterationPDE

end DeGiorgi
