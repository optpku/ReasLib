/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension.SmoothApproximation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.LpFunctionToolkit
import ReasLib.Analysis.Calculus.Gradient.Integrability

/-!
# Extension from a ball

The extension of smooth data is bounded in graph norm. Apply the same
estimate to differences, pass to the limit in the vector-valued Lᵖ space
and use closedness of the weak gradient. This includes the endpoint p = 1.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

open Metric Set
open scoped Topology

omit [NeZero d] in
theorem unitBallExtension_ae_differentiableAt {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ (unitBallExtension u) x := by
  have hloc := locallyLipschitz_unitBallExtension hu.locallyLipschitz.locallyLipschitzOn
  obtain ⟨_, h⟩ := hloc.exists_lipschitzWith_of_hasCompactSupport (unitBallExtension_hasCompactSupport u)
  exact h.ae_differentiableAt

omit [NeZero d] in
theorem gradient_unitBallExtension_sub_ae {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    gradient (unitBallExtension (fun x => u x - v x)) =ᵐ[volume]
      gradient (unitBallExtension u) - gradient (unitBallExtension v) := by
  rw [unitBallExtension_sub]
  filter_upwards [unitBallExtension_ae_differentiableAt hu, unitBallExtension_ae_differentiableAt hv]
    with x hx hy
  exact gradient_sub hx hy

theorem eLpNorm_gradient_unitBallExtension_rpow_le {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    eLpNorm (gradient (unitBallExtension u)) (ENNReal.ofReal p) volume ^ p ≤
      eLpNorm (gradient u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ^ p +
        CUnitBallExtensionGrad d p *
          (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ^ p +
           eLpNorm (gradient u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ^ p) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hm : AEStronglyMeasurable (gradient (unitBallExtension u)) volume := by
    simpa using (smoothInputUnitBallWitness hu 1).weakGrad_memLp.aestronglyMeasurable
  rw [← lintegral_rpow_norm_eq_eLpNorm_pow hp₀ hm,
    ← lintegral_rpow_norm_eq_eLpNorm_pow hp₀ hu.continuous_gradient.aestronglyMeasurable,
    ← lintegral_rpow_norm_eq_eLpNorm_pow hp₀ hu.continuous.aestronglyMeasurable]
  simpa only [norm_gradient_eq_norm_fderiv, Real.norm_eq_abs] using!
    lintegral_rpow_gradient_unitBallExtension_le hp hu

theorem eLpNorm_gradient_unitBallExtension_sub_rpow_le {p : ℝ} (hp : 1 ≤ p)
    {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    eLpNorm (gradient (unitBallExtension u) - gradient (unitBallExtension v))
        (ENNReal.ofReal p) volume ^ p ≤
      eLpNorm (gradient u - gradient v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ^ p +
        CUnitBallExtensionGrad d p *
          (eLpNorm (u - v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ^ p +
           eLpNorm (gradient u - gradient v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ^ p) := by
  have he : gradient (fun x => u x - v x) = gradient u - gradient v :=
    funext fun x => gradient_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)
  rw [← eLpNorm_congr_ae (gradient_unitBallExtension_sub_ae hu hv), ← he]
  exact eLpNorm_gradient_unitBallExtension_rpow_le hp (hu.sub hv)

/-- The extension operator is continuous on Lᵖ independently of derivatives. -/
theorem tendstoInLp_unitBallExtension {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u : E → ℝ} {φ : ℕ → E → ℝ}
    (h : TendstoInLp (ENNReal.ofReal p) (volume.restrict (ball 0 1)) φ u) :
    TendstoInLp (ENNReal.ofReal p) volume
      (fun n => unitBallExtension (φ n)) (unitBallExtension u) := by
  have hp₀ := zero_lt_one.trans_le hp
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => memLp_unitBallExtension hp₀ (h.memLpSeq n), memLp_unitBallExtension hp₀ h.memLp, ?_⟩
  have hc : CUnitBallExtensionFun d ^ (1 / p) ≠ ∞ := by unfold CUnitBallExtensionFun; finiteness
  have ht := ENNReal.Tendsto.const_mul h.tendsto_eLpNorm (Or.inr hc)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => ?_
  simpa only [unitBallExtension_sub] using! eLpNorm_unitBallExtension_le hp₀
    (fun x => φ n x - u x)

/-- Cauchy control of the full gradient. No coordinate sum is required. -/
theorem exists_tendstoInLp_gradient_unitBallExtension {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u : E → ℝ} {G : E → E} {φ : ℕ → E → ℝ}
    (hs : ∀ n, ContDiff ℝ 1 (φ n))
    (h : TendstoInLp (ENNReal.ofReal p) (volume.restrict (ball 0 1)) φ u)
    (hg : TendstoInLp (ENNReal.ofReal p) (volume.restrict (ball 0 1))
      (fun n => gradient (φ n)) G) :
    ∃ v, TendstoInLp (ENNReal.ofReal p) volume (fun n => gradient (unitBallExtension (φ n))) v := by
  have hp₀ := zero_lt_one.trans_le hp
  have hc : CUnitBallExtensionGrad d p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by norm_num))
  refine exists_tendstoInLp_of_cauchy_eLpNorm (fun n => ?_) ?_
  · simpa using (smoothInputUnitBallWitness (hs n) (ENNReal.ofReal p)).weakGrad_memLp
  have hv := h.tendsto_eLpNorm_sub_pair.ennrpow_const p
  have hw := hg.tendsto_eLpNorm_sub_pair.ennrpow_const p
  have ht := hw.add (ENNReal.Tendsto.const_mul (hv.add hw) (Or.inr hc))
  simp only [ENNReal.zero_rpow_of_pos hp₀, add_zero, mul_zero] at ht
  have hpow := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => eLpNorm_gradient_unitBallExtension_sub_rpow_le hp
      (hs n.1) (hs n.2))
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hp₀.ne', ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp₀)] using! hpow.ennrpow_const p⁻¹

theorem exists_unitBall_W1p_extension_of_one_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ,
      HasCompactSupport (unitBallExtension (d := d) u) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, unitBallExtension (d := d) u x = u x) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) := by
  have hp₀ := zero_lt_one.trans_le hp
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨φ, hs, _, hv, hg⟩ := hw.exists_smooth_approx_of_convex ENNReal.ofReal_ne_top
    isOpen_ball isBounded_ball (convex_ball _ _)
  have hd (n) : ContDiff ℝ 1 (φ n) := (hs n).of_le (by simp)
  obtain ⟨v, h⟩ := exists_tendstoInLp_gradient_unitBallExtension hp hd hv hg
  let w : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension u) univ :=
    MemW1pWitness.of_tendstoInLp (φ := fun n => unitBallExtension (φ n))
      (G := fun n => gradient (unitBallExtension (φ n)))
      (by rw [Measure.restrict_univ]; exact tendstoInLp_unitBallExtension hp hv)
      (by rw [Measure.restrict_univ]; exact h)
      (fun n => (smoothInputUnitBallWitness (hd n) (ENNReal.ofReal p)).isWeakGrad)
  refine ⟨w, unitBallExtension_hasCompactSupport u, fun _ hx => unitBallExtension_eq_of_mem_ball hx,
    lintegral_rpow_unitBallExtension_le hp₀ u, ?_⟩
  have hc : CUnitBallExtensionGrad d p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by norm_num))
  have ht := hg.tendsto_eLpNorm_self.ennrpow_const p
  have hm : AEStronglyMeasurable w.weakGrad volume := h.memLp.aestronglyMeasurable
  rw [lintegral_rpow_norm_eq_eLpNorm_pow hp₀ hm,
    lintegral_rpow_norm_eq_eLpNorm_pow hp₀ hw.weakGrad_memLp.aestronglyMeasurable,
    show (fun x => ENNReal.ofReal |u x| ^ p) = (fun x => ENNReal.ofReal ‖u x‖ ^ p) by
      simp [Real.norm_eq_abs], lintegral_rpow_norm_eq_eLpNorm_pow hp₀ hw.memLp.aestronglyMeasurable]
  exact le_of_tendsto_of_tendsto (h.tendsto_eLpNorm_self.ennrpow_const p)
    (ht.add (ENNReal.Tendsto.const_mul ((hv.tendsto_eLpNorm_self.ennrpow_const p).add ht)
      (Or.inr hc)))
    (Eventually.of_forall fun n => eLpNorm_gradient_unitBallExtension_rpow_le hp (hd n))

theorem exists_unitBall_W1p_extension
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ,
      HasCompactSupport (unitBallExtension (d := d) u) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, unitBallExtension (d := d) u x = u x) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) := by
  exact exists_unitBall_W1p_extension_of_one_le hp.le hw

theorem exists_smooth_global_approx_of_unitBallExtension
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ Gext : E → E,
      MemLp (unitBallExtension (d := d) u) (ENNReal.ofReal p) volume ∧
      (∀ i : Fin d, MemLp (fun x => Gext x i) (ENNReal.ofReal p) volume) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖Gext x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) ∧
      ∃ Φ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n)) ∧
        (∀ n, HasCompactSupport (Φ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => Φ n x - unitBallExtension (d := d) u x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) ∧
        ∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - Gext x i)
                (ENNReal.ofReal p) volume)
            atTop (nhds 0) := by
  obtain ⟨w, hc, _, hfun, hgrad⟩ := exists_unitBall_W1p_extension hp hw
  obtain ⟨φ, hs, hcomp, _, hv, hg⟩ := exists_smooth_compactSupport_W1p_approx_univ hp w hc
  exact ⟨w.weakGrad, by simpa using w.memLp, fun i => by simpa using w.weakGrad_component_memLp i,
    hfun, hgrad, φ, hs, hcomp, hv, hg⟩

/-- The explicit extension witness obtained by strong closure. -/
noncomputable def unitBallExtensionMemW1pWitness
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ :=
  (exists_unitBall_W1p_extension hp hw).choose

theorem exists_unitBall_W1p_extension'
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ uExt : E → ℝ, ∃ _ : MemW1pWitness (ENNReal.ofReal p) uExt Set.univ,
      HasCompactSupport uExt ∧
      (∀ x ∈ Metric.ball (0 : E) 1, uExt x = u x) := by
  rcases exists_unitBall_W1p_extension (d := d) hp hw with ⟨hwExt, hcpt, heq, _, _⟩
  exact ⟨_, hwExt, hcpt, heq⟩


end DeGiorgi
