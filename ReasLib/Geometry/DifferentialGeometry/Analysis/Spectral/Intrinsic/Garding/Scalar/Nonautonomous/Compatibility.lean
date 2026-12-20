/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.SobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.L2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.LaplacianDifferenceCore
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Agreement on the finite spectral core determines the H² → L² operator. -/
theorem lapHs_A20_of_core
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) (s : ℝ)
    (hcore : ∀ v : ScalarH2Core (g_fam (T : ℝ)),
        tensorHsZeroEquivL2
            (tensorResolventL2_isCompactOperator
              (g_fam (T : ℝ)) 0 0)
            (lapDiffA20 g_fam T s v.1) =
          lapDiffCore (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) v) :
      ∀ u : TensorHs (g_fam (T : ℝ)) 0 0 2,
        TensorHs.castEquiv
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) = 0)
            (lapDiffHs (g_fam (T : ℝ))
              (g_fam ((T : ℝ) - s)) 0
              (TensorHs.castEquiv
                (g := g_fam (T : ℝ)) (r := 0) (s := 0)
                (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) u)) =
          lapDiffA20 g_fam T s u := by
  classical
  intro u
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let h : SmoothRiemannianMetric I M := g_fam ((T : ℝ) - s)
  let J : TensorHs q 0 0 2 →L[ℝ]
      TensorHs q 0 0 (((0 : ℕ) : ℝ) + 2) :=
    (TensorHs.castEquiv
      (g := q) (r := 0) (s := 0)
      (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2)).toContinuousLinearEquiv.toContinuousLinearMap
  let K : TensorHs q 0 0 ((0 : ℕ) : ℝ) →L[ℝ]
      TensorHs q 0 0 0 :=
    (TensorHs.castEquiv
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) = 0)).toContinuousLinearEquiv.toContinuousLinearMap
  let L := K.comp ((lapDiffHs q h 0).comp J)
  let R := lapDiffA20 g_fam T s
  change L u = R u
  have hdense : DenseRange
      (ScalarH2Core q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (g := q) (r := 0) (s := 0) (σ := 2)).denseRange_val
  have heq :
      L ∘ (ScalarH2Core q).subtype =
        R ∘ (ScalarH2Core q).subtype := by
    funext v
    let U : SmoothCcTensor q 0 0 :=
      tensorHsSmoothRepr v.1 v.2
    have hrepr :
        ccTensorToHs q 0 2 U = v.1 := by
      simpa only [U, ccToHsLin_apply] using
        (ccToHsLin_repr q 0
          (show (0 : ℝ) ≤ 2 by norm_num) v.1 v.2)
    change L v.1 = R v.1
    rw [← hrepr]
    have hJ :
        J (ccTensorToHs q 0 2 U) =
          ccTensorToHs q 0 (((0 : ℕ) : ℝ) + 2) U := by
      apply TensorHs.ext
      funext i
      rfl
    rw [show L (ccTensorToHs q 0 2 U) =
        ccTensorToHs q 0 0
          (scalarLapDiffCc q h U) by
      change K (lapDiffHs q h 0
          (J (ccTensorToHs q 0 2 U))) = _
      rw [hJ, lapDiffHs_apply_ccTensorToHs]
      apply TensorHs.ext
      funext i
      rfl]
    apply TensorHs.ext
    funext i
    rw [ccTensorToHs_coeff]
    have hc := congrArg
      (fun Z : TensorL2 0 0 q =>
        tensorL2Coeff
          (tensorResolventL2_isCompactOperator
            q 0 0) Z i)
      (hcore v)
    simp only [tensorHsZeroEquivL2_tensorL2Coeff] at hc
    rw [lapDiffCore_eq_cc] at hc
    simpa only [R, q, h, U, hrepr] using hc.symm
  have hfun := hdense.equalizer L.continuous R.continuous heq
  exact congr_fun hfun u
theorem lapDiffHs_eq_A20
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ),
      ∀ u : TensorHs (g_fam (T : ℝ)) 0 0 2,
        TensorHs.castEquiv
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) = 0)
            (lapDiffHs (g_fam (T : ℝ))
              (g_fam ((T : ℝ) - s)) 0
              (TensorHs.castEquiv
                (g := g_fam (T : ℝ)) (r := 0) (s := 0)
                (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) u)) =
          lapDiffA20 g_fam T s u := by
  filter_upwards [(eventually_lapDiffA20_apply_scalarH2Core g_fam hG T).filter_mono
    (nhdsWithin_le_nhds : 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ))] with s hs
  exact lapHs_A20_of_core g_fam T s hs

end DifferentialGeometry.Analysis.Spectral

end
