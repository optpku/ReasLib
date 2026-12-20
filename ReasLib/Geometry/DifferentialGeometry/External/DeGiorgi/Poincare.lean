/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Analysis.Sobolev.Poincare
import ReasLib.Analysis.Sobolev.Convex
import ReasLib.Analysis.Calculus.Gradient.Euclidean
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WholeSpaceSobolev
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A single unit-ball constant valid for all finite exponents at least one.
It is four on the plane and six in dimension three. -/
noncomputable def CPoincVal (d : ℕ) : ℝ := 2 * lineMapIntegralFactor d

omit [NeZero d] in
@[deprecated_arg hd _hd (since := "2026-12-15")]
theorem C_poinc_val_pos (_hd : 0 < d) : 0 < CPoincVal d := by
  exact mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_lineMapIntegralFactor d))

theorem CPoincVal_two : CPoincVal 2 = 4 := by norm_num [CPoincVal]

/-- Pointwise Euclidean norm of the classical gradient of a smooth scalar
function, written in coordinates. This matches the weak-gradient norm used in
the Sobolev witness layer for smooth functions. -/
noncomputable def smoothGradNorm (u : E → ℝ) : E → ℝ :=
  fun x => ‖WithLp.toLp 2 (fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1))‖

omit [NeZero d] in
theorem norm_fderiv_eq_smoothGradNorm
    {u : E → ℝ} {x : E} :
    ‖fderiv ℝ u x‖ = smoothGradNorm u x := by
  rw [← norm_gradient_eq_norm_fderiv, gradient_eq_toLp_fderiv_single]
  rfl

omit [NeZero d] in
theorem smoothGradNorm_eq_zero_of_notMem_tsupport
    {u : E → ℝ} {x : E} (hx : x ∉ tsupport u) :
    smoothGradNorm u x = 0 := by
  rw [← norm_fderiv_eq_smoothGradNorm, fderiv_of_notMem_tsupport ℝ hx, norm_zero]

omit [NeZero d] in
theorem support_smoothGradNorm_subset_tsupport
    {u : E → ℝ} :
    Function.support (smoothGradNorm u) ⊆ tsupport u := by
  refine Function.support_subset_iff'.2 ?_
  intro x hx
  exact smoothGradNorm_eq_zero_of_notMem_tsupport hx

omit [NeZero d] in
theorem one_le_CPoincVal (d : ℕ) : 1 ≤ CPoincVal d := by
  unfold CPoincVal
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_lineMapIntegralFactor d)

/-- Approximation with prescribed zero boundary values preserves the diameter
estimate for all finite exponents at least one, independently of dimension. -/
theorem MemW01p.eLpNorm_le_of_diam_lt {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) {u : E → ℝ} (hu : MemW01p p u Ω)
    (hw : MemW1pWitness p u Ω) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ < D) :
    eLpNorm u p (volume.restrict Ω) ≤
      ENNReal.ofReal D * eLpNorm hw.weakGrad p (volume.restrict Ω) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨v, φ, hs, _, hsub, hf, hg⟩ := memW01p_iff_tendstoInLp.mp hu
  rw [← eLpNorm_congr_ae (v.weakGrad_ae_eq_of_one_le hΩ hp hp hw)]
  apply le_of_tendsto_of_tendsto hf.tendsto_eLpNorm_self
    (ENNReal.Tendsto.const_mul hg.tendsto_eLpNorm_self (Or.inr ENNReal.ofReal_ne_top))
  refine Eventually.of_forall fun n => ?_
  have h := (hs n).of_le (m := 1) (by simp)
  dsimp only
  rw [← eLpNorm_norm _ (hg.memLpSeq n).aestronglyMeasurable]
  simp only [norm_gradient_eq_norm_fderiv]
  rw [eLpNorm_norm _ (h.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  exact h.eLpNorm_le_of_support_diam_lt hp ht (hsub n) hD hd

/-- The diameter itself is admissible, even if attained on the set. -/
theorem MemW01p.eLpNorm_le_diam_mul {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    {u : E → ℝ} (hu : MemW01p p u Ω) (hw : MemW1pWitness p u Ω) :
    eLpNorm u p (volume.restrict Ω) ≤
      ENNReal.ofReal (Metric.diam Ω) * eLpNorm hw.weakGrad p (volume.restrict Ω) := by
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const
    (ENNReal.continuous_ofReal.continuousWithinAt (s := Ioi (Metric.diam Ω))).tendsto
    (Or.inr hw.weakGrad_memLp.eLpNorm_ne_top))
  filter_upwards [self_mem_nhdsWithin] with D hD
  exact hu.eLpNorm_le_of_diam_lt hΩ hp ht hw (Metric.diam_nonneg.trans (le_of_lt hD))
    fun x hx y hy => by
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hb hx hy) hD

omit [NeZero d] in
/-- Zero boundary values give a uniform Poincaré estimate by translation.
The exponent may be greater than or equal to the dimension. -/
theorem smoothCompactSupport_bound_on_bounded
    {Ω : Set E} (hd : 0 < d) (hΩ : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {u : E → ℝ}, ContDiff ℝ 1 u → tsupport u ⊆ Ω →
      eLpNorm u p (volume.restrict Ω) ≤ C * eLpNorm (smoothGradNorm u) p (volume.restrict Ω) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hsub⟩ := hΩ.subset_ball_lt (0 : ℝ) (0 : E)
  refine ⟨ENNReal.ofReal (2 * R), ENNReal.ofReal_lt_top, fun {u} hu hs => ?_⟩
  rw [show smoothGradNorm u = fun x => ‖fderiv ℝ u x‖ from
    funext fun _ => norm_fderiv_eq_smoothGradNorm.symm,
    eLpNorm_norm _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  exact hu.eLpNorm_le_of_support_diam_lt hp ht hs (by positivity) fun x hx y hy => by
    rw [← dist_eq_norm]
    exact mem_ball.mp (ball_subset_ball_two_mul_of_mem (hsub hy) (hsub hx))

omit [NeZero d] in
theorem smoothCompactSupport_L2_bound_on_bounded_ge_two
    {Ω : Set E} (hd : 2 ≤ d) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        eLpNorm u 2 (volume.restrict Ω) ≤
          C * eLpNorm (smoothGradNorm u) 2 (volume.restrict Ω) := by
  obtain ⟨C, hC, hb⟩ := smoothCompactSupport_bound_on_bounded
    (by omega : 0 < d) hΩ_bdd (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp)
  exact ⟨C, hC, fun hu _ hs => hb (hu.of_le (by simp)) hs⟩

theorem sphere_radial_integral_ball
    {R : ℝ} (_hR : 0 < R) {F : E → ℝ}
    (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    ∫ z in Metric.ball (0 : E) R, F z ∂volume =
    ∫ ω in Set.univ,
      (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E)))
      ∂(volume : Measure E).toSphere := by
  simpa only [setIntegral_univ, finrank_euclideanSpace_fin, zero_add] using
    (volume.integral_sphere_smul_ball hF).2.symm

@[deprecated_arg hR _hR (since := "2026-12-15")]
theorem polar_identity_ball
    {R : ℝ} (_hR : 0 < R) {f : E → ℝ}
    (hf : IntegrableOn (fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) R, f (s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ z in Metric.ball (0 : E) R, f z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume := by
  have h := volume.integral_sphere_smul_ball_rpow (x := (0 : E)) (R := R) (f := f)
    (by simpa only [sub_zero, smul_eq_mul, finrank_euclideanSpace_fin, mul_comm (f _)] using hf)
  simpa only [setIntegral_univ, finrank_euclideanSpace_fin, zero_add, sub_zero,
    smul_eq_mul, mul_comm (f _)] using h.2

omit [NeZero d] in
theorem norm_sub_le_integral_fderiv_along_segment
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x y : E) :
    ‖u x - u y‖ ≤ ∫ t in (0 : ℝ)..‖x - y‖,
      ‖fderiv ℝ u (x + t • (‖x - y‖⁻¹ • (y - x)))‖ := by
  exact (hu.of_le (m := 1) (by simp)).norm_sub_le_integral_fderiv_segment x y

@[deprecated_arg hR _hR (since := "2026-12-15")]
theorem star_shaped_polar_identity
    {R : ℝ} (_hR : 0 < R) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) (2 * R),
        (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ y in Metric.ball (0 : E) R, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by
  have h := volume.setIntegral_sphere_smul_rpow measurableSet_ball
    (Metric.ball_subset_ball_two_mul_of_mem hx) (g := f)
    (by simpa only [finrank_euclideanSpace_fin, norm_sub_rev x] using hf)
  simpa only [setIntegral_univ, finrank_euclideanSpace_fin, norm_sub_rev x] using h.2

theorem integral_norm_rpow_neg_ball {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (1 - (d : ℝ)) ∂volume =
    ↑d * (volume (Metric.ball (0 : E) 1)).toReal * R := by
  have hp : -(Module.finrank ℝ E : ℝ) < 1 - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  rw [Measure.integral_norm_rpow_ball volume hp hR, finrank_euclideanSpace_fin,
    add_sub_cancel, Real.rpow_one, div_one]
  rfl

omit [NeZero d] in
theorem riesz_kernel_integrable
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume := by
  have hp : -(Module.finrank ℝ E : ℝ) < 1 - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  exact ((locallyIntegrable_norm_rpow hp).integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall

theorem riesz_kernel_L1_bound
    {R : ℝ} (hR : 0 < R) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
    ∫ y in Metric.ball (0 : E) R,
      ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume ≤
    ↑d * (volume (Metric.ball (0 : E) 1)).toReal * (2 * R) := by
  simpa only [finrank_euclideanSpace_fin, Measure.real] using
    volume.integral_riesz_le (Metric.ball_subset_ball_two_mul_of_mem hx) (by positivity)

@[deprecated_arg hR _hR (since := "2026-12-15")]
theorem representation_formula_smooth
    {R : ℝ} (_hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
    ‖u x - ⨍ y in Metric.ball (0 : E) R, u y ∂volume‖ ≤
    (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
      ∫ y in Metric.ball (0 : E) R,
        ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
  simpa only [finrank_euclideanSpace_fin, Measure.real] using
    (hu.of_le (m := 1) (by simp)).norm_sub_setAverage_ball_le_riesz volume hx

-- Weighted power-mean inequality: (∫ f·w dμ)^p ≤ (∫ w dμ)^{p-1} · ∫ f^p · w dμ
-- for nonneg f, w and p > 1. Proved via Hölder's inequality at the lintegral level.
@[deprecated_arg hs _hs (since := "2026-12-15")]
theorem weighted_power_mean_setIntegral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (_hs : MeasurableSet s)
    {p : ℝ} (hp : 1 < p)
    {f w : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x)
    (hf_meas : AEMeasurable f (μ.restrict s))
    (hwi : IntegrableOn w s μ)
    (hfpwi : IntegrableOn (fun x => (f x) ^ p * w x) s μ) :
    (∫ x in s, f x * w x ∂μ) ^ p ≤
      (∫ x in s, w x ∂μ) ^ (p - 1) * ∫ x in s, (f x) ^ p * w x ∂μ := by
  exact integral_mul_rpow_le hp.le hf hw hf_meas hwi hfpwi

omit [NeZero d] in
/-- The segment estimate is uniform in the radius and exponent. -/
theorem poincare_smooth_ball {c : E} {R : ℝ} (hR : 0 < R)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fun x => u x - ⨍ y in ball c R, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (ball c R)) ≤
    ENNReal.ofReal (CPoincVal d * R) *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (ball c R)) := by
  rw [eLpNorm_norm _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  have hd : ∀ x ∈ ball c R, ∀ y ∈ ball c R, ‖x - y‖ ≤ 2 * R := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (mem_ball.mp (ball_subset_ball_two_mul_of_mem hy hx)).le
  refine (hu.eLpNorm_sub_average_le_of_convex volume measurableSet_ball
    isBounded_ball (convex_ball c R) (by positivity) hd hp).trans ?_
  rw [finrank_euclideanSpace_fin, CPoincVal, mul_assoc, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (one_le_lineMapIntegralFactor d)
      (inv_le_one_of_one_le₀ hp)) (by positivity))) _

omit [NeZero d] in
/-- Poincaré estimate at any positive scale, with the same bound for all
finite exponents at least one, including the endpoint. -/
theorem poincare_smooth_ball_zero {R : ℝ} (hR : 0 < R)
    {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) R, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) R)) ≤
    ENNReal.ofReal (2 ^ (d + 1) * R) *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) R)) := by
  refine (poincare_smooth_ball hR hp (hu.of_le (by simp))).trans ?_
  rw [CPoincVal, pow_succ, mul_comm (2 ^ d) (2 : ℝ)]
  gcongr
  exact lineMapIntegralFactor_le d

omit [NeZero d] in
theorem poincare_smooth_unitBall
    {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
    ENNReal.ofReal (CPoincVal d) *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  simpa only [mul_one] using poincare_smooth_ball
    (c := (0 : E)) one_pos hp (hu.of_le (by simp))

end DeGiorgi
