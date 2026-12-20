/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension.ApproximationControl

/-!
# Ball Extension Smooth Approximation

The explicit reflection with a cutoff is locally Lipschitz. Its weak
gradient therefore agrees almost everywhere with the shell formula.
The general Sobolev approximation theorem supplies smooth approximants.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

open SmoothApproximationInternal

abbrev exactUnitBallExtensionGrad (ψ : E → ℝ) : E → E :=
  SmoothApproximationInternal.exactUnitBallExtensionGrad (d := d) ψ

omit [NeZero d] in
theorem hasWeakPartials_of_global_smoothApprox
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ} {G : E → E} {Φ : ℕ → E → ℝ}
    (hv_memLp : MemLp v (ENNReal.ofReal p) volume)
    (hG_memLp : ∀ i : Fin d, MemLp (fun x => G x i) (ENNReal.ofReal p) volume)
    (hΦ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n))
    (hΦ_cpt : ∀ n, HasCompactSupport (Φ n))
    (hΦ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => Φ n x - v x) (ENNReal.ofReal p) volume)
        atTop (nhds 0))
    (hΦ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) :
    ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) v Set.univ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  let w n := MemW1pWitness.ofContDiffHasCompactSupport (p := ENNReal.ofReal p)
    (hΦ_smooth n) (hΦ_cpt n)
  intro i
  refine HasWeakPartialDeriv.of_tendstoInLp (u := Φ)
    (v := fun n x => (w n).weakGrad x i) (p := ENNReal.ofReal p) ?_ ?_ (fun n => (w n).isWeakGrad i)
  · exact tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => (w n).memLp,
      hv_memLp.restrict _, by simpa only [Measure.restrict_univ] using! hΦ_fun⟩
  · exact tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => (w n).weakGrad_component_memLp i,
      (hG_memLp i).restrict _, by simpa only [Measure.restrict_univ] using! hΦ_grad i⟩

theorem exactUnitBallExtensionGrad_ae_eq_gradient (ψ : E → ℝ) :
    exactUnitBallExtensionGrad ψ =ᵐ[volume] gradient (unitBallExtension ψ) := by
  rw [← smoothUnitBallExtensionGrad_eq_gradient]
  exact ae_eq_exactUnitBallExtensionGrad

theorem exactUnitBallExtensionGrad_bound
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (lintegral_rpow_gradient_unitBallExtension_le hp.le (hψ_smooth.of_le (by simp)))
  filter_upwards [exactUnitBallExtensionGrad_ae_eq_gradient ψ] with x hx
  rw [hx]

/-- Extension followed by global Sobolev approximation. -/
theorem smooth_input_unitBallExtension_smoothing
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hψ_cpt : HasCompactSupport ψ) :
    ∃ Gψ : E → E,
      MemLp (unitBallExtension (d := d) ψ) (ENNReal.ofReal p) volume ∧
      (∀ i : Fin d, MemLp (fun x => Gψ x i) (ENNReal.ofReal p) volume) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) ψ x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖Gψ x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) ∧
      ∃ Φ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n)) ∧
        (∀ n, HasCompactSupport (Φ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => Φ n x - unitBallExtension (d := d) ψ x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) ∧
        ∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - Gψ x i)
                (ENNReal.ofReal p) volume)
            atTop (nhds 0) := by
  have hψ : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by simp)
  let hw := smoothInputUnitBallWitness hψ (ENNReal.ofReal p)
  refine ⟨hw.weakGrad, by simpa using hw.memLp,
    fun i => by simpa using hw.weakGrad_component_memLp i,
    lintegral_rpow_unitBallExtension_le (zero_lt_one.trans hp) ψ,
    lintegral_rpow_gradient_unitBallExtension_le hp.le hψ, ?_⟩
  obtain ⟨Φ, hs, hc, _, hv, hg⟩ := exists_smooth_compactSupport_W1p_approx_univ hp hw
    (unitBallExtension_hasCompactSupport ψ)
  exact ⟨Φ, hs, hc, hv, hg⟩

omit [NeZero d] in
/-- Each component has at most the full vector energy. -/
theorem lintegral_rpow_abs_component_le_lintegral_rpow_norm
    {p : ℝ} (hp : 0 < p) {F : E → E} (i : Fin d) {μ : Measure E} :
    ∫⁻ x, (ENNReal.ofReal |F x i|) ^ p ∂μ ≤
      ∫⁻ x, (ENNReal.ofReal ‖F x‖) ^ p ∂μ := by
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ hp.le
  exact ENNReal.ofReal_le_ofReal (by
    simpa using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (x := F x) (i := i))

/-- A component of the weak gradient difference is controlled by the
gradient of the extension of the difference. -/
theorem weakGrad_component_cauchy_bound
    {p : ℝ} (hp : 1 < p)
    {ψ₁ ψ₂ : E → ℝ}
    (_hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (_hψ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₂)
    (_hψ₁_cpt : HasCompactSupport ψ₁) (_hψ₂_cpt : HasCompactSupport ψ₂)
    {G₁ G₂ : E → E} {i : Fin d}
    (_hG₁_wd : HasWeakPartialDeriv i (fun x => G₁ x i)
        (unitBallExtension (d := d) ψ₁) Set.univ)
    (_hG₂_wd : HasWeakPartialDeriv i (fun x => G₂ x i)
        (unitBallExtension (d := d) ψ₂) Set.univ)
    (_hG₁_memLp : MemLp (fun x => G₁ x i) (ENNReal.ofReal p) volume)
    (_hG₂_memLp : MemLp (fun x => G₂ x i) (ENNReal.ofReal p) volume) :
    ∫⁻ x, (ENNReal.ofReal |G₁ x i - G₂ x i|) ^ p ∂volume ≤
      ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) (fun x => ψ₁ x - ψ₂ x) x‖) ^ p
        ∂volume := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  have hs₁ : ContDiff ℝ 1 ψ₁ := _hψ₁_smooth.of_le (by simp)
  have hs₂ : ContDiff ℝ 1 ψ₂ := _hψ₂_smooth.of_le (by simp)
  let ψ := fun x => ψ₁ x - ψ₂ x
  let w := smoothInputUnitBallWitness (show ContDiff ℝ 1 ψ from hs₁.sub hs₂) q
  have hw : HasWeakPartialDeriv i (fun x => G₁ x i - G₂ x i) (unitBallExtension ψ) Set.univ := by
    rw [unitBallExtension_sub]
    exact _hG₁_wd.sub _hG₂_wd ((smoothInputUnitBallWitness hs₁ q).memLp.locallyIntegrable hq)
      ((smoothInputUnitBallWitness hs₂ q).memLp.locallyIntegrable hq)
      ((_hG₁_memLp.restrict _).locallyIntegrable hq) ((_hG₂_memLp.restrict _).locallyIntegrable hq)
  have he := hw.ae_eq isOpen_univ (w.isWeakGrad i)
    (((_hG₁_memLp.sub _hG₂_memLp).restrict _).locallyIntegrable hq)
    ((w.weakGrad_component_memLp i).locallyIntegrable hq)
  rw [Measure.restrict_univ] at he
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (lintegral_rpow_abs_component_le_lintegral_rpow_norm (zero_lt_one.trans hp) i)
  filter_upwards [he, exactUnitBallExtensionGrad_ae_eq_gradient ψ] with x hx heq
  change G₁ x i - G₂ x i = gradient (unitBallExtension ψ) x i at hx
  rw [hx, ← heq]

end DeGiorgi
