/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.HeatOutput
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def MemAllTensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) : Prop :=
  ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
    ∃ v : TensorHs (I := I) (M := M) g r s σ,
      tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) g r s) hσ v = u

theorem tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs (I := I) (M := M) g r s σ)
    (hv : tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        hσ v = u)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    v.coeff i = spectralCoeff (I := I) (M := M) g r s u i := by
  have h :=
    tensorHsToL2_tensorL2Coeff
      (I := I) (M := M)
      (h_compact := tensorResolventL2_isCompactOperator
        (I := I) (M := M) g r s) hσ v i
  rw [hv] at h
  rw [spectralCoeff_apply]
  exact h.symm

theorem spectralWeighted_summable_of_mem (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (u : TensorL2 r s g) (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i σ *
        (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) := by
  obtain ⟨v, hv⟩ := h_mem σ hσ
  simpa only [tensorHs_coeff_eq_spectralCoeff_of_toL2_eq g r s u hσ v hv] using
    v.weighted_summable

theorem chosenTensorHs_zero_coeff_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s) :
    (Classical.choose (h_mem 0 (le_refl (0 : ℝ)))).coeff i =
      spectralCoeff (I := I) (M := M) g r s u i :=
  tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u (le_refl (0 : ℝ))
    (Classical.choose (h_mem 0 (le_refl (0 : ℝ))))
    (Classical.choose_spec (h_mem 0 (le_refl (0 : ℝ)))) i

theorem spectral_smooth_realizes_as_smooth_of_mem_all_and_finite_support
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (hu_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u)).Finite) :
    ∃ T : SmoothCcTensor g r s, (T : TensorL2 r s g) = u := by
  obtain ⟨v₀, hv₀⟩ := h_mem 0 (le_refl (0 : ℝ))
  have h_coeff : v₀.coeff = spectralCoeff (I := I) (M := M) g r s u := by
    funext i
    exact tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u (le_refl (0 : ℝ)) v₀ hv₀ i
  have hv₀_fs : (Function.support v₀.coeff).Finite := by
    rw [h_coeff]; exact hu_fs
  refine ⟨tensorHsSmoothRepr (I := I) (M := M) v₀ hv₀_fs, ?_⟩
  rw [tensorHsSmoothRepr_toL2 (I := I) (M := M)
    (le_refl (0 : ℝ)) v₀ hv₀_fs]
  exact hv₀

def IteratedGardingExtensionBound (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Prop :=
  ∀ k : ℕ, ∃ σ : ℝ, ∃ _hσ : 0 ≤ σ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : TensorHs (I := I) (M := M) g r s σ)
      (hT_fs : (Function.support T.coeff).Finite),
      (wtwokTwoNorm (I := I) (M := M) g k
          (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)).toReal ≤
        C * ‖T‖

def EigenvalueTailSummable (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∃ p : ℝ, 0 < p ∧
    Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p))

/-- The tail estimate at p gives a summable order-k majorant as soon
as the field belongs to H^(k+p). -/
theorem spectralCoeff_frequency_summable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    {p : ℝ} (hs : Summable (fun i : TensorSpectral.TensorEigenIdx (I := I) g r s =>
      tensorSobolevWeight i (-p))) (k : ℕ) (hσ : 0 ≤ (k : ℝ) + p)
    (v : TensorHs g r s ((k : ℝ) + p))
    (hv : tensorHsToL2 (tensorResolventL2_isCompactOperator g r s) hσ v = u) :
    Summable (fun i => |spectralCoeff g r s u i| * i.fst.frequency ^ k) := by
  have H := (v.weighted_abs_summable_and_le hs
    (t := (k : ℝ) / 2) (by ring)).1
  exact H.congr fun i => by
    rw [tensorHs_coeff_eq_spectralCoeff_of_toL2_eq g r s u hσ v hv,
      tensorSobolevWeight_half_natCast]

def TensorSuperCriticalReconstruct (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Prop :=
  ∀ w : TensorL2 r s g,
    (∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (2 * k) 2
        (fun y => (tensorL2ChartComponent (I := I) (M := M) g r s w α P₀ y))
        (chartTargetEuclid (I := I) (M := M) α)) →
    ∃ T : SmoothCcTensor g r s, (T : TensorL2 r s g) = w

def SpectralChartRegularity (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∀ u : TensorL2 r s g, MemAllTensorHs (I := I) (M := M) g r s u →
    ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k 2
        (fun y => (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ y))
        (chartTargetEuclid (I := I) (M := M) α)

theorem spectralSmooth_realizesAsSmooth_of_reduction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_regularity : SpectralChartRegularity (I := I) (M := M) g r s)
    (h_recon : TensorSuperCriticalReconstruct (I := I) (M := M) g r s) :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s := by
  intro u h_mem
  exact h_recon u (fun k α P₀ => h_regularity u h_mem (2 * k) α P₀)

end MetricRealization
end Spectral
end Analysis
end DifferentialGeometry

end
