/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension.Geometry
import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction
import ReasLib.Geometry.Euclidean.Inversion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.LocallyLipschitz.ChainRule
import ReasLib.MeasureTheory.Measure.Haar.Average

/-!
# Ball Extension Rough Input

Analytic bounds, measurable-function interfaces, and rough-input witness
packaging for the explicit unit-ball extension operator.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Explicit `L^p` constant from the unit-ball extension estimate. -/
abbrev CUnitBallExtensionFun (d : ℕ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))

/-- Explicit gradient-side constant from the smooth unit-ball extension estimate. -/
abbrev CUnitBallExtensionGrad (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1)

omit [NeZero d] in
lemma unitBallCutoff_eq_zero_of_two_le_norm {x : E} (hx : 2 ≤ ‖x‖) :
    unitBallCutoff (d := d) x = 0 := by
  unfold unitBallCutoff
  rw [max_eq_right (by linarith), min_eq_right (by positivity)]

omit [NeZero d] in
lemma unitBallExtension_eq_zero_of_two_le_norm {u : E → ℝ} {x : E}
    (hx : 2 ≤ ‖x‖) :
    unitBallExtension (d := d) u x = 0 := by
  rw [unitBallExtension, unitBallCutoff_eq_zero_of_two_le_norm (d := d) hx, zero_mul]


omit [NeZero d] in
lemma support_unitBallExtension_subset (u : E → ℝ) :
    Function.support (unitBallExtension u) ⊆ ball (0 : E) 2 := by
  refine Function.support_subset_iff'.mpr fun x hx => unitBallExtension_eq_zero_of_two_le_norm ?_
  simpa only [mem_ball, dist_zero_right, not_lt] using hx

omit [NeZero d] in
private lemma unitBallExtension_eq_zero_of_not_mem_closedBall_two {u : E → ℝ} {x : E}
    (hx : x ∉ Metric.closedBall (0 : E) 2) :
    unitBallExtension (d := d) u x = 0 := by
  apply unitBallExtension_eq_zero_of_two_le_norm (d := d)
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  linarith

omit [NeZero d] in
lemma unitBallExtension_hasCompactSupport (u : E → ℝ) :
    HasCompactSupport (unitBallExtension (d := d) u) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) 2) isClosed_closedBall
  intro x hx
  exact unitBallExtension_eq_zero_of_not_mem_closedBall_two (d := d) hx

omit [NeZero d] in
theorem lipschitzWith_unitBallCutoff : LipschitzWith 1 (unitBallCutoff (d := d)) := by
  have h : LipschitzWith 1 (fun x : E => 2 - ‖x‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  exact (h.max_const 0).const_min 1

omit [NeZero d] in
/-- Beyond radius two the cutoff vanishes. Thus the truncated retraction
can be replaced everywhere in the product by a nonexpansive map. -/
theorem unitBallExtension_eq_cutoff_mul_inversion (u : E → ℝ) (x : E) :
    unitBallExtension u x = unitBallCutoff x * u (EuclideanGeometry.ballInversion 0 1 x) := by
  rw [unitBallExtension]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [unitBallRetraction_eq_self_of_norm_le_one hx,
      EuclideanGeometry.ballInversion_of_mem (by simpa [mem_closedBall] using hx)]
  rcases lt_or_ge ‖x‖ 2 with hy | hy
  · rw [unitBallRetraction_eq_inversion_of_mem_outerShell ⟨hx, hy⟩,
      EuclideanGeometry.ballInversion_of_lt (by simpa using hx)]
  · rw [unitBallCutoff_eq_zero_of_two_le_norm hy, zero_mul, zero_mul]

omit [NeZero d] in
theorem locallyLipschitz_unitBallExtension {u : E → ℝ}
    (hu : LocallyLipschitzOn (closedBall 0 1) u) :
    LocallyLipschitz (unitBallExtension u) := by
  obtain ⟨K, hK⟩ := hu.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have h : LipschitzWith K (fun x : E => u (EuclideanGeometry.ballInversion 0 1 x)) := by
    intro x y
    have hm := EuclideanGeometry.mapsTo_ballInversion (c := (0 : E)) zero_le_one
    refine (hK (hm (Set.mem_univ x)) (hm (Set.mem_univ y))).trans ?_
    exact mul_le_mul_right (by simpa using
      EuclideanGeometry.lipschitzWith_ballInversion (c := (0 : E)) zero_le_one x y) _
  have hm : ContDiff ℝ 1 (fun a : ℝ × ℝ => a.1 * a.2) := contDiff_fst.mul contDiff_snd
  rw [funext (unitBallExtension_eq_cutoff_mul_inversion u)]
  exact hm.locallyLipschitz.comp (lipschitzWith_unitBallCutoff.locallyLipschitz.prodMk
    h.locallyLipschitz)

/-- A weak derivative on the whole space with the actual gradient as representative. -/
noncomputable def smoothInputUnitBallWitness {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (p : ℝ≥0∞) :
    MemW1pWitness p (unitBallExtension u) Set.univ :=
  .of_locallyLipschitz_hasCompactSupport
    (locallyLipschitz_unitBallExtension hu.locallyLipschitz.locallyLipschitzOn)
    (unitBallExtension_hasCompactSupport u) p isOpen_univ

omit [NeZero d] in
@[simp] theorem smoothInputUnitBallWitness_weakGrad {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (p : ℝ≥0∞) :
    (smoothInputUnitBallWitness hu p).weakGrad = gradient (unitBallExtension u) := rfl

omit [NeZero d] in
private theorem measurable_unitBallRetraction :
    Measurable (unitBallRetraction (d := d)) := by
  classical
  unfold unitBallRetraction
  refine Measurable.piecewise (measurableSet_le measurable_norm measurable_const) measurable_id ?_
  refine Measurable.piecewise (measurableSet_lt measurable_norm measurable_const) ?_
    measurable_const
  exact ((measurable_norm.pow_const 2).inv).smul measurable_id

omit [NeZero d] in
private theorem measurable_unitBallCutoff :
    Measurable (unitBallCutoff (d := d)) := by
  unfold unitBallCutoff
  exact measurable_const.min ((measurable_const.sub measurable_norm).max measurable_const)

omit [NeZero d] in
theorem measurable_unitBallExtension
    {u : E → ℝ} (hu : Measurable u) :
    Measurable (unitBallExtension (d := d) u) := by
  unfold unitBallExtension
  exact (measurable_unitBallCutoff (d := d)).mul (hu.comp (measurable_unitBallRetraction (d := d)))

/-- A sphere is negligible for both the value and the gradient integrals. -/
lemma lintegral_ball_two_eq_add_outerShell (f : E → ℝ≥0∞) :
    (∫⁻ x in ball (0 : E) 2, f x) =
      (∫⁻ x in ball (0 : E) 1, f x) + ∫⁻ x in unitBallOuterShell, f x := by
  rw [ball_zero_two_eq_ball_zero_one_union_outerShell_union_sphere,
    lintegral_union Metric.isClosed_sphere.measurableSet disjoint_ball_zero_one_outerShell_union_sphere,
    setLIntegral_measure_zero _ _ (Measure.addHaar_sphere _ _ _), add_zero,
    lintegral_union measurableSet_unitBallOuterShell disjoint_ball_zero_one_outerShell]

omit [NeZero d] in
private lemma lintegral_outerShell_le {f : E → ℝ≥0∞} (g : E → ℝ≥0∞)
    (h : ∀ x ∈ unitBallOuterShell, f x ≤ g (EuclideanGeometry.inversion 0 1 x)) :
    (∫⁻ x in unitBallOuterShell, f x) ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
      ∫⁻ x in ball (0 : E) 1, g x := by
  refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_unitBallOuterShell).mpr
    (Eventually.of_forall h))).trans ?_
  exact (lintegral_outerShell_comp_inversion_le g).trans
    (mul_le_mul_right (lintegral_mono_set unitBallInnerShell_subset_ball_zero_one) _)

/-- Pullback through the retraction has the same cost for every nonnegative
integrand. This includes indicators of null sets. -/
theorem lintegral_unitBallRetraction_le (g : E → ℝ≥0∞) :
    (∫⁻ x in ball (0 : E) 2, g (unitBallRetraction x)) ≤
      CUnitBallExtensionFun d * ∫⁻ x in ball (0 : E) 1, g x := by
  rw [lintegral_ball_two_eq_add_outerShell, CUnitBallExtensionFun, add_mul, one_mul]
  apply add_le_add
  · exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr
      (Eventually.of_forall fun x hx => by rw [unitBallRetraction_eq_self_of_mem_ball hx]))
  · exact lintegral_outerShell_le g fun x hx => by
      rw [unitBallRetraction_eq_inversion_of_mem_outerShell hx]

theorem map_unitBallRetraction_le :
    (volume.restrict (ball (0 : E) 2)).map unitBallRetraction ≤
      CUnitBallExtensionFun d • volume.restrict (ball (0 : E) 1) :=
  Measure.map_le_smul_of_lintegral_comp_le measurable_unitBallRetraction
    fun g _ => lintegral_unitBallRetraction_le g

theorem quasiMeasurePreserving_unitBallRetraction :
    QuasiMeasurePreserving unitBallRetraction (volume.restrict (ball (0 : E) 2))
      (volume.restrict (ball (0 : E) 1)) :=
  ⟨measurable_unitBallRetraction, Measure.absolutelyContinuous_of_le_smul map_unitBallRetraction_le⟩

theorem aestronglyMeasurable_unitBallExtension {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (ball (0 : E) 1))) :
    AEStronglyMeasurable (unitBallExtension u) volume := by
  have hm : AEStronglyMeasurable (unitBallExtension u) (volume.restrict (ball (0 : E) 2)) :=
    measurable_unitBallCutoff.aestronglyMeasurable.mul
      (hu.comp_quasiMeasurePreserving quasiMeasurePreserving_unitBallRetraction)
  simpa only [Set.indicator_eq_self.mpr (support_unitBallExtension_subset u)] using
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hm

theorem aestronglyMeasurable_unitBallExtension_of_memLp
    {p : ℝ≥0∞} {u : E → ℝ}
    (hu : MemLp u p (volume.restrict (Metric.ball (0 : E) 1))) :
    AEStronglyMeasurable (unitBallExtension (d := d) u) volume := by
  exact aestronglyMeasurable_unitBallExtension hu.aestronglyMeasurable

private lemma lintegral_rpow_abs_unitBallExtension_ball_two_le
    {p : ℝ} (hp : 0 ≤ p) {u : E → ℝ} :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume := by
  apply le_trans _ (lintegral_unitBallRetraction_le (fun x => (ENNReal.ofReal |u x|) ^ p))
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp
  have h : |unitBallCutoff (d := d) x| ≤ 1 := by
    unfold unitBallCutoff
    rw [abs_of_nonneg (le_min zero_le_one (le_max_right _ _))]
    exact min_le_left _ _
  rw [unitBallExtension, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

private lemma lintegral_rpow_norm_fderiv_unitBallExtension_ball_two_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  rw [lintegral_ball_two_eq_add_outerShell]
  apply add_le_add
  · exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr
      (Eventually.of_forall fun x hx => by rw [fderiv_unitBallExtension_eq_of_mem_ball hx]))
  let Φ : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |u x|) ^ p
  let Ψ : E → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p
  have hm : Measurable Ψ :=
    ENNReal.continuous_rpow_const.measurable.comp
      ((hu.continuous_fderiv one_ne_zero).measurable.norm.ennreal_ofReal)
  refine (lintegral_outerShell_le (fun x => (2 : ℝ≥0∞) ^ (p - 1) * (Φ x + Ψ x)) ?_).trans_eq ?_
  · intro x hx
    have h := norm_fderiv_unitBallExtension_le_of_mem_outerShell hu.differentiable_one hx
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _)] at h'
    exact (ENNReal.rpow_le_rpow h' (by positivity)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  · rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right _ hm, ← mul_assoc]

theorem smooth_unitBallExtension_W1p_estimate
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume
    ∧
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by
  exact ⟨lintegral_rpow_abs_unitBallExtension_ball_two_le (d := d) (by linarith : 0 ≤ p),
    lintegral_rpow_norm_fderiv_unitBallExtension_ball_two_le (d := d) hp hu⟩

/-- Full-space energy bound, including the two interfaces. -/
theorem lintegral_rpow_gradient_unitBallExtension_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ x, (ENNReal.ofReal ‖gradient (unitBallExtension u) x‖) ^ p) ≤
      (∫⁻ x in ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p) +
        CUnitBallExtensionGrad d p *
          (∫⁻ x in ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p) := by
  simp_rw [norm_gradient_eq_norm_fderiv]
  have hsub : tsupport (unitBallExtension u) ⊆ closedBall (0 : E) 2 :=
    closure_minimal ((support_unitBallExtension_subset u).trans ball_subset_closedBall)
      isClosed_closedBall
  rw [lintegral_eq_restrict_of_zero_off (show MeasurableSet (closedBall (0 : E) 2) from measurableSet_closedBall),
    Measure.restrict_congr_set (volume.closedBall_ae_eq_ball_of_pos 0 (by norm_num : (0 : ℝ) < 2))]
  · exact (smooth_unitBallExtension_W1p_estimate hp hu).2
  · intro x hx
    simp [fderiv_of_notMem_tsupport ℝ (mt (@hsub x) hx),
      ENNReal.zero_rpow_of_pos (lt_of_lt_of_le zero_lt_one hp)]


def smoothUnitBallExtensionGrad (u : E → ℝ) : E → E :=
  fun x => WithLp.toLp 2 fun i =>
    (fderiv ℝ (unitBallExtension (d := d) u) x) (EuclideanSpace.single i 1)

omit [NeZero d] in
theorem smoothUnitBallExtensionGrad_eq_gradient (u : E → ℝ) :
    smoothUnitBallExtensionGrad u = gradient (unitBallExtension u) :=
  (gradient_eq_toLp_fderiv_single _).symm

def unitBallShellFormula (u : E → ℝ) : E → ℝ :=
  fun x => (2 - ‖x‖) * u (EuclideanGeometry.inversion (0 : E) 1 x)

omit [NeZero d] in
lemma unitBallExtension_eq_shellFormula_of_mem_outerShell
    {u : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallExtension (d := d) u x = unitBallShellFormula (d := d) u x := by
  rw [unitBallExtension, unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hx,
    unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx, unitBallShellFormula]

omit [NeZero d] in
lemma contDiffOn_unitBallShellFormula
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiffOn ℝ 1 (unitBallShellFormula (d := d) u) (unitBallOuterShell (d := d)) := by
  have hnorm :
      ContDiffOn ℝ 1 (fun x : E => ‖x‖) (unitBallOuterShell (d := d)) := by
    refine ContDiffOn.norm (𝕜 := ℝ) contDiffOn_id ?_
    intro x hx
    have hx0 : 0 < ‖x‖ := by linarith [hx.1]
    intro hxz
    simp [hxz] at hx0
  have hscalar :
      ContDiffOn ℝ 1 (fun x : E => 2 - ‖x‖) (unitBallOuterShell (d := d)) :=
    contDiffOn_const.sub hnorm
  have hinv :
      ContDiffOn ℝ 1 (fun x : E => EuclideanGeometry.inversion (0 : E) 1 x)
        (unitBallOuterShell (d := d)) := by
    have hne : ∀ x ∈ unitBallOuterShell (d := d), ‖x‖ ≠ 0 := by
      intro x hx
      exact ne_of_gt (by linarith [hx.1])
    have hfactor : ContDiffOn ℝ 1 (fun x : E => (1 / ‖x‖) ^ (2 : ℕ))
        (unitBallOuterShell (d := d)) :=
      (contDiffOn_const.div hnorm hne).pow 2
    have hscaled : ContDiffOn ℝ 1 (fun x : E => (1 / ‖x‖) ^ (2 : ℕ) • x)
        (unitBallOuterShell (d := d)) :=
      contDiff_smul.comp_contDiffOn (hfactor.prodMk contDiffOn_id)
    exact hscaled.congr fun x hx => by
      rw [EuclideanGeometry.inversion, dist_zero_right]
      simp only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero]
  exact hscalar.mul (hu.comp_contDiffOn hinv)

omit [NeZero d] in
/-- Zero-extension of a compactly supported local `W₀^{1,p}` witness to all of
`ℝ^d`. -/
theorem zeroExtend_memW01p_p
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω) :
    MemW01p (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  exact hv.indicator hΩ.measurableSet (Set.subset_univ _)

/-- Global smooth compactly supported approximation for a local witness whose
support is already compactly contained in the source open set. -/
theorem exists_global_smooth_W1p_approx_of_localizedWitness
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                Ω.indicator (fun y => hw.weakGrad y i) x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by
  have hu0 : MemW01p (ENNReal.ofReal p) u Ω :=
    memW01p_of_memW1p_of_tsupport_subset hΩ hp hw.memW1p hu_compact hu_sub
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨φ, hs, hc, _, h, k⟩ := hu0.exists_tendstoInLp_indicator hΩ hw
  rw [Set.indicator_eq_self.mpr ((subset_tsupport _).trans hu_sub)] at h
  refine ⟨φ, hs, hc, h.tendsto_eLpNorm, fun i => ?_⟩
  have he (x : E) : (Ω.indicator hw.weakGrad x) i = Ω.indicator (fun y => hw.weakGrad y i) x := by
    by_cases hx : x ∈ Ω <;> simp [hx]
  simpa only [Pi.sub_apply, gradient_apply_eq_fderiv_single, he] using! (k.eval_piLp i).tendsto_eLpNorm

omit [NeZero d] in
theorem norm_fderiv_eq_norm_partials_local
    {f : E → ℝ} {x : E} :
    ‖fderiv ℝ f x‖ =
      ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
  rw [← norm_gradient_eq_norm_fderiv, gradient_eq_toLp_fderiv_single]

omit [NeZero d] in
theorem aestronglyMeasurable_euclidean_of_components_local
    {G : E → E}
    (hG_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume) :
    AEStronglyMeasurable G volume := by
  exact AEStronglyMeasurable.of_eval_piLp hG_comp

theorem lintegral_rpow_norm_eq_eLpNorm_pow
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  simpa using (eLpNorm_ofReal_rpow_eq_lintegral hp hf).symm

theorem lintegral_rpow_unitBallExtension_le {p : ℝ} (hp : 0 < p) (u : E → ℝ) :
    (∫⁻ x, (ENNReal.ofReal |unitBallExtension u x|) ^ p) ≤ CUnitBallExtensionFun d *
      ∫⁻ x in ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p := by
  rw [lintegral_eq_restrict_of_zero_off (s := ball (0 : E) 2) measurableSet_ball]
  · exact lintegral_rpow_abs_unitBallExtension_ball_two_le hp.le
  intro x hx
  have h0 := Function.support_subset_iff'.mp (support_unitBallExtension_subset u) x hx
  simp [h0, hp]

lemma lintegral_rpow_abs_unitBallExtension_sub_le_local
    {p : ℝ} (hp : 0 < p) {u v : E → ℝ} :
    ∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by
  simpa only [unitBallExtension_sub] using
    lintegral_rpow_unitBallExtension_le hp (fun x => u x - v x)

private theorem tendsto_pair_sum_atTop_zero
    {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto (fun nm : ℕ × ℕ => a nm.1 + a nm.2) atTop (nhds 0) := by
  rw [← Filter.prod_atTop_atTop_eq]
  simpa using (ha.comp Filter.tendsto_fst).add (ha.comp Filter.tendsto_snd)

theorem tendsto_zero_of_le_pair_sum
    {b : ℕ × ℕ → ℝ≥0∞} {a : ℕ → ℝ≥0∞}
    (hb : ∀ nm : ℕ × ℕ, b nm ≤ a nm.1 + a nm.2)
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto b atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pair_sum_atTop_zero ha) (fun _ => bot_le) hb

theorem eLpNorm_unitBallExtension_le {p : ℝ} (hp : 0 < p) (u : E → ℝ) :
    eLpNorm (unitBallExtension u) (ENNReal.ofReal p) volume ≤
      CUnitBallExtensionFun d ^ (1 / p) *
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball (0 : E) 1)) := by
  by_cases hf : AEStronglyMeasurable u (volume.restrict (ball (0 : E) 1))
  · simpa only [ENNReal.toReal_ofReal hp.le] using
      eLpNorm_le_mul_of_lintegral_rpow_le_mul (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top (aestronglyMeasurable_unitBallExtension hf) hf
        (c := CUnitBallExtensionFun d)
        (by simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal hp.le] using
          lintegral_rpow_unitBallExtension_le hp u)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top]
    · exact le_top
    · unfold CUnitBallExtensionFun
      positivity

theorem memLp_unitBallExtension {p : ℝ} (hp : 0 < p) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (ball (0 : E) 1))) :
    MemLp (unitBallExtension u) (ENNReal.ofReal p) volume := by
  refine (eLpNorm_unitBallExtension_le hp u).trans_lt ?_
  exact ENNReal.mul_lt_top (by unfold CUnitBallExtensionFun; finiteness) hu.eLpNorm_lt_top

theorem eLpNorm_unitBallExtension_sub_le_local
    {p : ℝ} (hp : 1 < p) {u v : E → ℝ} :
    eLpNorm (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
      (ENNReal.ofReal p) volume
      ≤
    (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
      eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  simpa only [unitBallExtension_sub] using
    eLpNorm_unitBallExtension_le (zero_lt_one.trans hp) (fun x => u x - v x)

omit [NeZero d] in
theorem eLpNorm_component_le
    {p : ℝ} {F : E → E} {i : Fin d} {μ : Measure E} :
    eLpNorm (fun x => F x i) (ENNReal.ofReal p) μ ≤ eLpNorm F (ENNReal.ofReal p) μ := by
  exact eLpNorm_eval_piLp_le _ F i

end DeGiorgi
