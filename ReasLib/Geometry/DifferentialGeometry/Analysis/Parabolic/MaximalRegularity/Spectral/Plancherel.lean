/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.L2Space.Parseval
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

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

omit [NeZero (Module.finrank ℝ E)] in
lemma countable_tensorEigenIdx
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Countable (TensorEigenIdx (I := I) (M := M) g r s) := by
  have : Countable (TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :=
    TensorNonzeroResolventEigenvalue.countable_ofCompact
      (I := I) (M := M) g r s h_compact
  infer_instance

lemma ae_all_coeff_eq {ι : Type*} [Countable ι] {μ : Measure ℝ}
    {gfam f : ι → ℝ → ℝ} (h : ∀ i, gfam i =ᵐ[μ] f i) :
    ∀ᵐ t ∂μ, ∀ i, gfam i t = f i t :=
  (MeasureTheory.ae_all_iff).2 h

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorHsWeightMulCoeffSqLeNormSq {a : ℝ}
    (T : TensorHs (I := I) (M := M) g r s a)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i a * (T.coeff i) ^ 2 ≤ ‖T‖ ^ 2 := by
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)).weighted_sq_le_norm_sq
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) T i

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorHsAbsCoeffLe {a : ℝ}
    (T : TensorHs (I := I) (M := M) g r s a)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    |T.coeff i| ≤
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i a))⁻¹ * ‖T‖ := by
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)).abs_coeff_le
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) T i

def tensorHsCoeffL {a : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    TensorHs (I := I) (M := M) g r s a →L[ℝ] ℝ :=
  (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)).evalCLM
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) i

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHsCoeffL_apply {a : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (T : TensorHs (I := I) (M := M) g r s a) :
    tensorHsCoeffL (I := I) (M := M) i T = T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorHsCoeffL_opNorm_le {a : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorHsCoeffL (I := I) (M := M) (a := a) i‖ ≤
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i a))⁻¹ :=
  (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)).norm_evalCLM_le
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) i

def timeModeCoeff {a : ℝ} {T : ℝ}
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T :=
  (tensorHsCoeffL (I := I) (M := M) i).compLpL 2 (timeMeasure T) f

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_coeFn {a : ℝ} {T : ℝ}
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M) f i =ᵐ[timeMeasure T]
      fun t => (f t).coeff i := by
  have h := (tensorHsCoeffL (I := I) (M := M) i).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) f
  exact h.trans
    (Eventually.of_forall fun t => tensorHsCoeffL_apply (I := I) (M := M) i (f t))

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_add {a : ℝ} {T : ℝ}
    (f₁ f₂ : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M) (f₁ + f₂) i =
      timeModeCoeff (I := I) (M := M) f₁ i +
        timeModeCoeff (I := I) (M := M) f₂ i := by
  unfold timeModeCoeff
  rw [map_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_smul {a : ℝ} {T : ℝ} (c : ℝ)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M) (c • f) i =
      c • timeModeCoeff (I := I) (M := M) f i := by
  unfold timeModeCoeff
  rw [map_smul]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_timeModeCoeff_le {a : ℝ} {T : ℝ}
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖timeModeCoeff (I := I) (M := M) f i‖ ≤
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i a))⁻¹ * ‖f‖ := by
  refine le_trans
    (((tensorHsCoeffL (I := I) (M := M) i).compLpL 2
      (timeMeasure T)).le_opNorm f) ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  exact le_trans
    (ContinuousLinearMap.norm_compLpL_le
      (tensorHsCoeffL (I := I) (M := M) i))
    (tensorHsCoeffL_opNorm_le (I := I) (M := M) i)

omit [NeZero (Module.finrank ℝ E)] in
theorem integrable_timeModeCoeff_sq {a : ℝ} {T : ℝ}
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Integrable (fun t => (timeModeCoeff (I := I) (M := M) f i t) ^ 2)
      (timeMeasure T) :=
  (Lp.memLp (timeModeCoeff (I := I) (M := M) f i)).integrable_sq

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_timeModeCoeff_sq_eq_integral {a : ℝ} {T : ℝ}
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) T,
        (timeModeCoeff (I := I) (M := M) f i t) ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral (timeModeCoeff (I := I) (M := M) f i)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, sq_abs]

omit [NeZero (Module.finrank ℝ E)] in
theorem integrable_weight_mul_coeff_sq {a : ℝ} {T : ℝ}
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Integrable (fun t => tensorSobolevWeight (I := I) (M := M) i a *
      ((f t).coeff i) ^ 2) (timeMeasure T) := by
  refine ((integrable_timeModeCoeff_sq (I := I) (M := M) f i).const_mul
    (tensorSobolevWeight (I := I) (M := M) i a)).congr ?_
  filter_upwards [timeModeCoeff_coeFn (I := I) (M := M) f i] with t ht
  rw [ht]

section PlancherelFubini

variable {a : ℝ} {T : ℝ}
  (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)

omit [NeZero (Module.finrank ℝ E)] in
theorem hasSum_weight_mul_norm_timeModeCoeff_sq
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    HasSum (fun i => tensorSobolevWeight (I := I) (M := M) i a *
      ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) (‖f‖ ^ 2) := by
  have := countable_tensorEigenIdx
    (I := I) (M := M) (g := g) (r := r) (s := s) h_compact
  exact Lp.hasSum_weighted_sq_of_coeff f (timeModeCoeff (I := I) (M := M) f)
    (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i a) TensorHs.coeff
    ((TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)).hasSum_sq
      (TensorHs.norm_sq_eq_tsum (I := I) (M := M))) (timeModeCoeff_coeFn (I := I) (M := M) f)

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_weight_mul_norm_timeModeCoeff_sq
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i a *
      ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
  exact (hasSum_weight_mul_norm_timeModeCoeff_sq (I := I) (M := M) h_compact (f := f)).summable

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_sq_eq_tsum_timeModeCoeff
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    ‖f‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i a *
        ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2 := by
  exact (hasSum_weight_mul_norm_timeModeCoeff_sq (I := I) (M := M) h_compact (f := f)).tsum_eq.symm

end PlancherelFubini

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_sq_le_of_weighted_perMode_le {a b : ℝ} {T : ℝ} {C : ℝ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (gT : timeL2 (TensorHs (I := I) (M := M) g r s b) T)
    (fT : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (hbound : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      tensorSobolevWeight (I := I) (M := M) i b *
          ‖timeModeCoeff (I := I) (M := M) gT i‖ ^ 2 ≤
        C ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
          ‖timeModeCoeff (I := I) (M := M) fT i‖ ^ 2)) :
    ‖gT‖ ^ 2 ≤ C ^ 2 * ‖fT‖ ^ 2 := by
  exact hasSum_le hbound
    (hasSum_weight_mul_norm_timeModeCoeff_sq (I := I) (M := M) h_compact (f := gT))
    ((hasSum_weight_mul_norm_timeModeCoeff_sq (I := I) (M := M) h_compact (f := fT)).mul_left (C ^ 2))

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_le_of_weighted_perMode_le {a b : ℝ} {T : ℝ} {C : ℝ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hC : 0 ≤ C)
    (gT : timeL2 (TensorHs (I := I) (M := M) g r s b) T)
    (fT : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (hbound : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      tensorSobolevWeight (I := I) (M := M) i b *
          ‖timeModeCoeff (I := I) (M := M) gT i‖ ^ 2 ≤
        C ^ 2 * (tensorSobolevWeight (I := I) (M := M) i a *
          ‖timeModeCoeff (I := I) (M := M) fT i‖ ^ 2)) :
    ‖gT‖ ≤ C * ‖fT‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  exact norm_sq_le_of_weighted_perMode_le (I := I) (M := M) h_compact gT fT hbound

def timeModeSynthesisPointwise {b : ℝ}
    (cFam : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i b *
      (cFam i) ^ 2)) :
    TensorHs (I := I) (M := M) g r s b where
  coeff := cFam
  weighted_summable := hsum

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma timeModeSynthesisPointwise_coeff {b : ℝ}
    (cFam : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i b *
      (cFam i) ^ 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (timeModeSynthesisPointwise (I := I) (M := M) cFam hsum).coeff i =
      cFam i := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_injective {b : ℝ} {T : ℝ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    {f₁ f₂ : timeL2 (TensorHs (I := I) (M := M) g r s b) T}
    (h : ∀ i, timeModeCoeff (I := I) (M := M) f₁ i =
      timeModeCoeff (I := I) (M := M) f₂ i) :
    f₁ = f₂ := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff,
    norm_sq_eq_tsum_timeModeCoeff (I := I) (M := M) h_compact (f := f₁ - f₂)]
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
  intro i
  have he : timeModeCoeff (I := I) (M := M) (f₁ - f₂) i = 0 :=
    (map_sub ((tensorHsCoeffL (I := I) (M := M) i).compLpL 2 (timeMeasure T)) f₁ f₂).trans
      (sub_eq_zero.mpr (h i))
  simp [he]

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
