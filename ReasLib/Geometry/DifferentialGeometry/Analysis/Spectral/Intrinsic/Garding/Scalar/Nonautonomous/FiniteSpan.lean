/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.UniformBound
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricDifference_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ((T : ℝ) - s ∈ D.regular) ∧
              metricCauchySchwarzBound (I := I) (g_fam (T : ℝ))
                (ccTensorBilinSymm (I := I) (g_fam (T : ℝ))
                  (metricDifferenceCcTensor (I := I) (M := M)
                    (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s))))
                (1 / 4 : ℝ) ∧
              ∀ i x,
                riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ))
                    0 (2 + i) x
                    ((iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 2 i
                      (metricDifferenceCcTensor (I := I) (M := M)
                        (g_fam (T : ℝ))
                        (g_fam ((T : ℝ) - s)))).toSection x) ≤ B i := by
  classical
  obtain ⟨ρ₀, hρ₀, hmetric⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.metric_c1_span
      (I := I) g_fam hG hab (by norm_num : (0 : ℝ) < 1 / 4)
  let ρ : ℝ := min 1 ρ₀
  have hρ : 0 < ρ := lt_min one_pos hρ₀
  have hρone : ρ ≤ 1 := min_le_left _ _
  have hρ₀' : ρ ≤ ρ₀ := min_le_right _ _
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc ((T : ℝ) - h) (T : ℝ)
  let P : ℝ → SmoothCcTensor q 0 2 := fun t ↦
    metricDifferenceCcTensor (I := I) (M := M) q (g_fam t)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc
  have hKreg : K ⊆ D.regular := by
    intro t ht
    apply hab
    dsimp only [K] at ht
    exact ⟨hleft.trans ht.1, ht.2.trans hT.2⟩
  have hPjoint : JointlySmoothCcTensorFamily q 0 2 D.regular P := by
    simpa only [P, q] using metricDifference_joint (I := I) (M := M) g_fam hG q
  obtain ⟨B, hB, hjet⟩ := joint_jet_bdd (I := I) (M := M) q 0 2 P
    hK hKreg hPjoint
  refine ⟨B, hB, ?_⟩
  intro s hs
  have htK : (T : ℝ) - s ∈ K := by
    change (T : ℝ) - h ≤ (T : ℝ) - s ∧ (T : ℝ) - s ≤ T
    constructor <;> linarith [hs.1, hs.2]
  have hvar : (T : ℝ) - s ∈ Set.Icc a b := by
    exact ⟨hleft.trans htK.1, htK.2.trans hT.2⟩
  have hdist : |((T : ℝ) - s) - (T : ℝ)| ≤ ρ₀ := by
    rw [show ((T : ℝ) - s) - (T : ℝ) = -s by ring, abs_neg,
      abs_of_nonneg hs.1]
    exact hs.2.trans (hhρ.trans hρ₀')
  have hsup := hmetric (T : ℝ) hT ((T : ℝ) - s) hvar hdist
  have hbound : metricCauchySchwarzBound (I := I) q
      (ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s))) (1 / 4 : ℝ) := by
    intro y v w
    rw [metricDifference_bilin (I := I) (M := M)]
    have hnorm :
        DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := I) 0
          (g_fam ((T : ℝ) - s)) q q y ≤ 1 / 4 := by
      exact (DifferentialGeometry.CheegerGromovCompactness.derivNorm_le_sup
        (I := I) (K := Set.univ) isCompact_univ (a := 0) (p := 1)
        (by omega) (g_fam ((T : ℝ) - s)) q q (Set.mem_univ y)).trans
        (by simpa only [q] using hsup)
    have heval := DifferentialGeometry.CheegerGromovCompactness.metricDifference_abs_le
      (I := I) (g_fam ((T : ℝ) - s)) q q y v w
    have hfinal :
        |(g_fam ((T : ℝ) - s)).inner y v w - q.inner y v w| ≤
          (1 / 4 : ℝ) * Real.sqrt (q.inner y v v) *
            Real.sqrt (q.inner y w w) :=
      heval.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
    simpa only [q, P, sub_apply] using hfinal
  refine ⟨hab hvar, ?_, ?_⟩
  · simpa only [q, P] using hbound
  · intro i x
    simpa only [q, P] using hjet i ((T : ℝ) - s) htK x

theorem cc_a2_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          (∀ s ∈ Set.Icc (0 : ℝ) h, (T : ℝ) - s ∈ D.regular) ∧
          ∀ n : ℕ, ∃ Cmid : ℝ, 0 ≤ Cmid ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ∀ (F : Finset
                  (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
                    (I := I) (M := M) (g_fam (T : ℝ)) 0 0))
                (v : TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0 0)
                (hv : (Function.support v.coeff).Finite),
                hv.toFinset ⊆ F →
                  2 * ∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                        (v.coeff i *
                          tensorL2Coeff (I := I) (M := M)
                            (tensorResolventL2_isCompactOperator
                              (I := I) (M := M) (g_fam (T : ℝ)) 0 0)
                            (SmoothCcTensor.toL2
                              (scalarLapDiffCc (I := I) (g_fam (T : ℝ))
                                (g_fam ((T : ℝ) - s))
                                (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) ≤
                    ((5 : ℝ) / 3) *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i
                            ((n + 1 : ℕ) : ℝ) * (v.coeff i) ^ 2) +
                      Cmid *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                            (v.coeff i) ^ 2) := by
  classical
  obtain ⟨ρ, hρ, hρone, hspan⟩ := metricDifference_span g_fam hG hab
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  obtain ⟨J, hJ, hdata⟩ := hspan T hT h hh hhρ hleft
  exact ⟨fun s hs => (hdata s hs).1,
    scalarLapDiff_galerkin_uniform (g_fam (T : ℝ)) (fun s => g_fam ((T : ℝ) - s))
      (Set.Icc (0 : ℝ) h) J hJ (fun s hs => (hdata s hs).2)⟩

end DifferentialGeometry.Analysis.Spectral
