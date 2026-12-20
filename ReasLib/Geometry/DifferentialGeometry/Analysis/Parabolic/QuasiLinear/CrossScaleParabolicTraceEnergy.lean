/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTrace
import ReasLib.MeasureTheory.Integral.Countable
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
  [FiniteDimensional ℝ E]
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

namespace CrossScaleField

variable (u : CrossScaleField (I := I) (M := M) g r s a T)

theorem perMode_energyIdentity
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i t) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (u.coeffFun i 0) ^ 2 +
        ∫ τ in (0 : ℝ)..t,
          2 * (tensorSobolevWeight (I := I) (M := M) i (a + 1) *
            ((u.coeffFun i τ) * (u.lowRegularity.deriv τ).coeff i)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  set w := tensorSobolevWeight (I := I) (M := M) i (a + 1) with hw_def
  rw [u.coeffFun_sq_eq i h0 ht, mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  ring

def energyIntegrand
    (i : TensorEigenIdx (I := I) (M := M) g r s) (τ : ℝ) : ℝ :=
  2 * (tensorSobolevWeight (I := I) (M := M) i (a + 1) *
    ((u.coeffFun i τ) * (u.lowRegularity.deriv τ).coeff i))

lemma tsum_energyIntegrand_eq (τ : ℝ) :
    ∑' i, u.energyIntegrand i τ =
      2 * ∑' i, tensorSobolevWeight (I := I) (M := M) i (a + 1) *
        ((u.coeffFun i τ) * (u.lowRegularity.deriv τ).coeff i) := by
  unfold energyIntegrand
  rw [← tsum_mul_left]

lemma ae_finset_abs_energyIntegrand_le :
    ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ S : Finset (TensorEigenIdx (I := I) (M := M) g r s),
      ∑ i ∈ S, |u.energyIntegrand i τ| ≤ 2 * (‖u.highRegularity τ‖ * ‖u.lowRegularity.deriv τ‖) := by
  filter_upwards [u.ae_coeffFun_eq_hiL2] with τ hτ S
  simp only [energyIntegrand, hτ, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_abs_crossPairing_le (u.highRegularity τ) (u.lowRegularity.deriv τ) S) zero_le_two

lemma integrableOn_energyIntegrand
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (u.energyIntegrand i) (Set.Ioc (0 : ℝ) t) volume := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hcoeff_cont : ContinuousOn (u.coeffFun i) (Set.Icc (0 : ℝ) t) :=
    (u.continuousOn_coeffFun i).mono (fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩)
  have hderiv_int : IntegrableOn (fun τ => (u.lowRegularity.deriv τ).coeff i)
      (Set.Ioc (0 : ℝ) t) volume := by
    have h := u.intervalIntegrable_deriv_coeffFun i h0 ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at h
    exact h
  have hsubIcc : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) t :=
    fun x hx => ⟨le_of_lt hx.1, hx.2⟩
  have hprod : IntegrableOn
      (fun τ => (u.coeffFun i τ) * (u.lowRegularity.deriv τ).coeff i) (Set.Ioc (0 : ℝ) t) volume :=
    MeasureTheory.IntegrableOn.continuousOn_mul_of_subset hcoeff_cont hderiv_int
      isCompact_Icc measurableSet_Ioc hsubIcc
  exact (hprod.const_mul (tensorSobolevWeight i (a + 1))).const_mul 2

lemma integrableOn_energyBound :
    IntegrableOn (fun s => 2 * (‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖)) (Set.Icc (0 : ℝ) T) volume :=
  u.integrableOn_normMul.const_mul 2

private theorem energySum_bound {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable (fun i => ∫ s in Ioc 0 t, ‖u.energyIntegrand i s‖) ∧
      ∑' i, ∫ s in Ioc 0 t, ‖u.energyIntegrand i s‖ ≤
        ∫ s in Ioc 0 t, 2 * (‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖) := by
  have hsub : Ioc 0 t ⊆ Icc 0 T := fun _ hx => ⟨hx.1.le, hx.2.trans ht.2⟩
  refine summable_integral_norm_and_tsum_le_of_finset
    (fun i => u.integrableOn_energyIntegrand i ht) (u.integrableOn_energyBound.mono_set hsub) ?_
  intro S
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    u.ae_finset_abs_energyIntegrand_le] with s hs
  simpa only [Real.norm_eq_abs] using hs S

lemma summable_integral_norm_energyIntegrand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Summable (fun i => ∫ s, ‖u.energyIntegrand i s‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) t))) := by
  exact (u.energySum_bound ht).1

lemma summable_intervalIntegral_energyIntegrand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Summable (fun i => ∫ s in (0 : ℝ)..t, u.energyIntegrand i s) := by
  refine (u.summable_integral_norm_energyIntegrand ht).of_norm_bounded ?_
  intro i
  rw [intervalIntegral.integral_of_le ht.1]
  exact norm_integral_le_integral_norm _

/-- The energy increment is the sum of the increments in the individual modes. -/
theorem hasSum_energyIncrement (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasSum (fun i => ∫ s in (0 : ℝ)..t, u.energyIntegrand i s)
      (‖u.repr t‖ ^ 2 - ‖u.repr 0‖ ^ 2) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [u.normSq_repr hT ht, u.normSq_repr hT h₀]
  refine ((u.summable_coeffFun_sq hT ht).hasSum.sub
    (u.summable_coeffFun_sq hT h₀).hasSum).congr_fun fun i => ?_
  exact (sub_eq_iff_eq_add'.mpr (u.perMode_energyIdentity i ht)).symm

theorem energyIdentity (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u.repr t‖ ^ 2 = ‖u.repr 0‖ ^ 2 +
      ∑' i, ∫ s in (0 : ℝ)..t, u.energyIntegrand i s := by
  exact sub_eq_iff_eq_add'.mp (u.hasSum_energyIncrement hT ht).tsum_eq.symm

/-- Interchange of sums and time integrals follows by comparing the two energy
identities. This also covers spectra with an uncountable index set. -/
theorem tsum_intervalIntegral_energyIntegrand_eq
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∑' i, (∫ s in (0 : ℝ)..t, u.energyIntegrand i s) =
      ∫ s in (0 : ℝ)..t, ∑' i, u.energyIntegrand i s := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  have hT := h.trans_le ht.2
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [(u.hasSum_energyIncrement hT ht).tsum_eq, (u.repr_trace hT).2.2 0 t h₀ ht]
  refine Filter.EventuallyEq.intervalIntegral_eq_of_mem_Icc ?_ h₀ ht
  filter_upwards [u.ae_coeffFun_eq_hiL2] with s hs
  simp only [u.tsum_energyIntegrand_eq, hs, crossPairing]

theorem normSq_repr_le_initial_add_integral (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u.repr t‖ ^ 2 ≤ ‖u.repr 0‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, 2 * (‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖) := by
  rw [u.energyIdentity hT ht, intervalIntegral.integral_of_le ht.1]
  refine add_le_add le_rfl ((Summable.tsum_le_tsum ?_
    (u.summable_intervalIntegral_energyIntegrand ht) (u.energySum_bound ht).1).trans
    (u.energySum_bound ht).2)
  intro i
  rw [intervalIntegral.integral_of_le ht.1]
  exact (Real.le_norm_self _).trans (norm_integral_le_integral_norm _)

/-- A uniform estimate in the two ambient Bochner spaces, in either time direction. -/
theorem abs_normSq_repr_sub_le (hT : 0 < T) {b c : ℝ} (hb : b ∈ Icc 0 T) (hc : c ∈ Icc 0 T) :
    |‖u.repr c‖ ^ 2 - ‖u.repr b‖ ^ 2| ≤ 2 * ‖u.highRegularity‖ * ‖u.lowRegularity.deriv‖ := by
  rw [(u.repr_trace hT).2.2 b c hb hc, ← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  have hμ : volume.restrict (uIoc b c) ≤ timeMeasure T :=
    Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hb hc)) le_rfl
  refine Lp.norm_integral_le_of_bound_mul hμ u.highRegularity u.lowRegularity.deriv zero_le_two
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_crossPairing_le _ _) zero_le_two

lemma continuousOn_intervalIntegral_energyIntegrand
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, u.energyIntegrand i s) (Icc (0 : ℝ) T) := by
  rcases le_or_gt 0 T with hT' | hT'
  · have hint : IntegrableOn (u.energyIntegrand i) (uIcc (0 : ℝ) T) volume := by
      rw [uIcc_of_le hT']
      exact (u.integrableOn_energyIntegrand i ⟨hT', le_rfl⟩).congr_set_ae
        (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := T) (μ := volume)).symm
    have hcont := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
      (f := u.energyIntegrand i) (μ := volume) hint
    rwa [uIcc_of_le hT'] at hcont
  · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _

lemma norm_intervalIntegral_energyIntegrand_le (hT : 0 < T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖∫ s in (0 : ℝ)..t, u.energyIntegrand i s‖ ≤
      ∫ s, ‖u.energyIntegrand i s‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) T)) := by
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) T :=
    fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩
  rw [intervalIntegral.integral_of_le ht.1]
  calc ‖∫ s in Set.Ioc (0 : ℝ) t, u.energyIntegrand i s‖
      ≤ ∫ s in Set.Ioc (0 : ℝ) t, ‖u.energyIntegrand i s‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioc (0 : ℝ) T, ‖u.energyIntegrand i s‖ := by
        refine setIntegral_mono_set
          ((u.integrableOn_energyIntegrand i ⟨hT.le, le_rfl⟩).norm)
          (ae_of_all _ (fun s => norm_nonneg _)) (LE.le.eventuallyLE hsub)

theorem continuousOn_normSq_repr (hT : 0 < T) :
    ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) := by
  exact ((u.repr_trace hT).1.norm.pow 2)

end CrossScaleField

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry
