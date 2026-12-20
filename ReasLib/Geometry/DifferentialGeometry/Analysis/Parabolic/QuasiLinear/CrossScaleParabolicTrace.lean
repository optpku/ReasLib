/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.LionsMagenes
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Space
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}


omit [NeZero (Module.finrank ℝ E)] in
lemma abs_coeff_le_norm {σ : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    |T.coeff i| ≤ (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ * ‖T‖ := by
  exact (TensorHs.coordinates (g := g) (r := r) (s := s) (σ := σ)).abs_coeff_le
    TensorHs.norm_sq_eq_tsum T i

def coeffCLM {σ : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    TensorHs (I := I) (M := M) g r s σ →L[ℝ] ℝ :=
  (TensorHs.coordinates (g := g) (r := r) (s := s) (σ := σ)).evalCLM
    TensorHs.norm_sq_eq_tsum i

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma coeffCLM_apply {σ : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i T = T.coeff i := rfl

theorem sq_eq_base_add_integral_of_indefinite
    {c d : ℝ → ℝ} {t₀ t : ℝ}
    (hd : IntervalIntegrable d volume t₀ t)
    (hc : ∀ x ∈ uIcc t₀ t, c x - c t₀ = ∫ r in t₀..x, d r) :
    c t ^ 2 = c t₀ ^ 2 + ∫ s in t₀..t, 2 * c s * d s := by
  apply sub_eq_iff_eq_add'.mp
  simpa only [Real.norm_eq_abs, sq_abs, Real.inner_apply, mul_assoc] using
    hd.norm_sq_sub_eq_integral_of_sub_eq hc

structure CrossScaleField (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : ℝ) (T : ℝ) where
  highRegularity : timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T
  lowRegularity : timeH1 (TensorHs (I := I) (M := M) g r s a) T
  link : ∀ᵐ t ∂(timeMeasure T),
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) (highRegularity t) = lowRegularity.toFun t

namespace CrossScaleField

variable (u : CrossScaleField (I := I) (M := M) g r s a T)

def coeffFun (i : TensorEigenIdx (I := I) (M := M) g r s) (t : ℝ) : ℝ :=
  (u.lowRegularity.toFun t).coeff i

omit [NeZero (Module.finrank ℝ E)] in
lemma coeffFun_eq_integral (i : TensorEigenIdx (I := I) (M := M) g r s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u.coeffFun i t =
      u.lowRegularity.initial.coeff i + ∫ s in (0 : ℝ)..t, (u.lowRegularity.deriv s).coeff i := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hcomm : ∫ s in (0 : ℝ)..t, (u.lowRegularity.deriv s).coeff i =
      (coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i)
        (∫ s in (0 : ℝ)..t, u.lowRegularity.deriv s) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm
      (coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i)
      (u.lowRegularity.intervalIntegrable_deriv h0 ht)]
    rfl
  have hval : u.coeffFun i t =
      (coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i) (u.lowRegularity.toFun t) := rfl
  rw [hval, timeH1.toFun_apply, map_add, hcomm]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma continuousOn_coeffFun (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ContinuousOn (u.coeffFun i) (Icc (0 : ℝ) T) := by
  exact (coeffCLM (σ := a) i).continuous.comp_continuousOn u.lowRegularity.continuousOn_toFun

omit [NeZero (Module.finrank ℝ E)] in
lemma ae_coeffFun_eq_hiL2 :
    ∀ᵐ t ∂(timeMeasure T), ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      u.coeffFun i t = (u.highRegularity t).coeff i := by
  filter_upwards [u.link] with t ht i
  have := congrArg (fun T => TensorHs.coeff T i) ht
  simpa only [coeffFun, tensorHsInclusion_coeff_apply] using this.symm

omit [NeZero (Module.finrank ℝ E)] in
lemma ae_finset_top_sq_le (S : Finset (TensorEigenIdx (I := I) (M := M) g r s)) :
    ∀ᵐ t ∂(timeMeasure T),
      ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u.coeffFun i t) ^ 2 ≤
        ‖u.highRegularity t‖ ^ 2 := by
  filter_upwards [u.ae_coeffFun_eq_hiL2] with t ht
  simp_rw [ht]
  exact (TensorHs.coordinates (g := g) (r := r) (s := s) (σ := a + 2)).sum_sq_le
    TensorHs.norm_sq_eq_tsum (u.highRegularity t) S

omit [NeZero (Module.finrank ℝ E)] in
lemma intervalIntegrable_deriv_coeffFun
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun τ => (u.lowRegularity.deriv τ).coeff i) volume t₀ t := by
  have hbase : IntervalIntegrable (fun τ => u.lowRegularity.deriv τ) volume t₀ t :=
    u.lowRegularity.intervalIntegrable_deriv ht₀ ht
  have hcomp : IntervalIntegrable
      (fun τ => coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)
        i (u.lowRegularity.deriv τ)) volume t₀ t :=
    intervalIntegrable_iff.mpr
      ((coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i).integrable_comp
        (intervalIntegrable_iff.mp hbase))
  simpa only [coeffCLM_apply] using hcomp

omit [NeZero (Module.finrank ℝ E)] in
lemma coeffFun_sq_eq (i : TensorEigenIdx (I := I) (M := M) g r s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    (u.coeffFun i t) ^ 2 = (u.coeffFun i t₀) ^ 2 +
      ∫ s in t₀..t, 2 * (u.coeffFun i s) * (u.lowRegularity.deriv s).coeff i := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  refine sq_eq_base_add_integral_of_indefinite
    (u.intervalIntegrable_deriv_coeffFun i ht₀ ht) (fun x hx => ?_)
  have hxmem : x ∈ Icc (0 : ℝ) T := uIcc_subset_Icc ht₀ ht hx
  rw [u.coeffFun_eq_integral i hxmem, u.coeffFun_eq_integral i ht₀]
  rw [add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left
    (u.intervalIntegrable_deriv_coeffFun i h0 hxmem)
    (u.intervalIntegrable_deriv_coeffFun i h0 ht₀)

omit [NeZero (Module.finrank ℝ E)] in
lemma ae_abs_finset_crossPairing_le :
    ∀ᵐ τ ∂(timeMeasure T),
      ∀ S : Finset (TensorEigenIdx (I := I) (M := M) g r s),
        |∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (a + 1) *
          (u.coeffFun i τ * (u.lowRegularity.deriv τ).coeff i)| ≤
            ‖u.highRegularity τ‖ * ‖u.lowRegularity.deriv τ‖ := by
  filter_upwards [u.ae_coeffFun_eq_hiL2] with τ hs S
  simp_rw [hs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_abs_crossPairing_le (u.highRegularity τ) (u.lowRegularity.deriv τ) S)

omit [NeZero (Module.finrank ℝ E)] in
lemma integrableOn_normMul :
    IntegrableOn (fun s => ‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖) (Set.Icc (0 : ℝ) T) volume := by
  exact (Lp.memLp u.highRegularity).norm.integrable_mul (Lp.memLp u.lowRegularity.deriv).norm

omit [NeZero (Module.finrank ℝ E)] in
/-- The middle Sobolev scale is the pivot for the two adjacent orders. -/
theorem exists_continuous_trace (hT : 0 < T) :
    ∃ U : ℝ → TensorHs g r s (a + 1), ContinuousOn U (Icc 0 T) ∧
      (U =ᵐ[timeMeasure T] fun t =>
        tensorHsInclusion (by linarith : a + 1 ≤ a + 2) (u.highRegularity t)) ∧
      (∀ t ∈ Icc 0 T, ∀ i, (U t).coeff i = u.coeffFun i t) ∧
      ∀ b c, b ∈ Icc 0 T → c ∈ Icc 0 T →
        ‖U c‖ ^ 2 - ‖U b‖ ^ 2 =
          ∫ t in b..c, 2 * crossPairing (u.highRegularity t) (u.lowRegularity.deriv t) := by
  let J := tensorHsInclusion (g := g) (r := r) (s := s) (by linarith : a + 1 ≤ a + 2)
  let K := tensorHsInclusion (g := g) (r := r) (s := s) (by linarith : a ≤ a + 1)
  have hdual (x y) : inner ℝ (J x) y =
      inner ℝ (TensorHs.rescaleEquivL2 x) (TensorHs.rescaleEquivL2 (K y)) :=
    (crossPairing_inclusion x y).symm.trans (crossPairing_eq_inner_rescaleEquiv x (K y))
  have hlink : (fun t => K (J (u.highRegularity t))) =ᵐ[timeMeasure T] u.lowRegularity.toFun := by
    filter_upwards [u.link] with t ht
    dsimp only [K, J]
    rw [← tensorHsInclusion_trans_apply]
    exact ht
  obtain ⟨U, hc, he, hp, hE⟩ := exists_intermediate_trace J K
    TensorHs.rescaleEquivL2 TensorHs.rescaleEquivL2 (tensorHsInclusion_injective _) hdual hT hlink
  refine ⟨U, hc, he, ?_, ?_⟩
  · intro t ht i
    exact congrArg (fun x => TensorHs.coeff x i) (hp t ht)
  · intro b c hb hc
    simp_rw [crossPairing_eq_inner_rescaleEquiv]
    exact hE b c hb hc

omit [NeZero (Module.finrank ℝ E)] in
lemma summable_coeffFun_sq (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2) := by
  obtain ⟨U, _, _, he, _⟩ := u.exists_continuous_trace hT
  simp_rw [← he t ht]
  exact (U t).weighted_summable

open Classical in
def repr (t : ℝ) : TensorHs (I := I) (M := M) g r s (a + 1) :=
  if h : Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2) then
    { coeff := fun i => u.coeffFun i t, weighted_summable := h }
  else 0

omit [NeZero (Module.finrank ℝ E)] in
lemma repr_coeff_of_summable {t : ℝ}
    (h : Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (u.repr t).coeff i = u.coeffFun i t := by
  rw [repr, dite_eq_left h]

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma repr_coeff (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (u.repr t).coeff i = u.coeffFun i t :=
  u.repr_coeff_of_summable (u.summable_coeffFun_sq hT ht) i

omit [NeZero (Module.finrank ℝ E)] in
lemma normSq_repr (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u.repr t‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2 := by
  rw [TensorHs.norm_sq_eq_tsum]
  exact tsum_congr (fun i => by rw [u.repr_coeff hT ht])


omit [NeZero (Module.finrank ℝ E)] in
theorem repr_trace (hT : 0 < T) :
    ContinuousOn u.repr (Icc 0 T) ∧
      (u.repr =ᵐ[timeMeasure T] fun t =>
        tensorHsInclusion (by linarith : a + 1 ≤ a + 2) (u.highRegularity t)) ∧
      ∀ b c, b ∈ Icc 0 T → c ∈ Icc 0 T →
        ‖u.repr c‖ ^ 2 - ‖u.repr b‖ ^ 2 =
          ∫ t in b..c, 2 * crossPairing (u.highRegularity t) (u.lowRegularity.deriv t) := by
  obtain ⟨U, hc, ha, he, hE⟩ := u.exists_continuous_trace hT
  have hp : EqOn u.repr U (Icc 0 T) := by
    intro t ht
    ext i
    rw [u.repr_coeff hT ht, he t ht]
  refine ⟨hc.congr hp, ?_, ?_⟩
  · filter_upwards [ha, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht ht'
    exact (hp ht').trans ht
  · intro b c hb hc
    rw [hp hb, hp hc, hE b c hb hc]

omit [NeZero (Module.finrank ℝ E)] in
theorem continuousOn_repr : ContinuousOn u.repr (Icc 0 T) := by
  rcases lt_or_ge 0 T with hT | hT
  · exact (u.repr_trace hT).1
  · exact (subsingleton_Icc_of_ge hT).continuousOn _

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_uniform_bound (hT : 0 < T) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ S : Finset (TensorEigenIdx (I := I) (M := M) g r s),
      ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2 ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (u.continuousOn_repr.norm.pow 2)
  refine ⟨B, fun t ht S => ?_⟩
  simp_rw [← u.repr_coeff hT ht]
  exact ((TensorHs.coordinates (g := g) (r := r) (s := s) (σ := a + 1)).sum_sq_le
    TensorHs.norm_sq_eq_tsum (u.repr t) S).trans (hB (mem_image_of_mem _ ht))

end CrossScaleField


end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry
