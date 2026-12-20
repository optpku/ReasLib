/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.Cross
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.Local
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Metric

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ F] [T2Space N] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem edistOf_localPullMetric_le
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (x y : M) :
    riemannianEDistOf g (f x) (f y) ≤ riemannianEDistOf (localPullMetric g f hf) x y := by
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(localPullMetric g f hf).toRiemannianMetric⟩
  have henorm : ∀ (p : N) (v : TangentSpace J p),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
    intro p v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  change riemannianEDist J (f x) (f y) ≤ riemannianEDist I x y
  by_contra hnot
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
    exists_lt_of_riemannianEDist_lt (lt_of_not_ge hnot)
  have hmap : ContMDiffOn 𝓘(ℝ) J 1 (f ∘ γ) (Icc 0 1) :=
    (hf.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
  have hbound := riemannianEDist_le_pathELength (x := f x) (y := f y) hmap
    (by simp only [Function.comp_apply, hγ0])
    (by simp only [Function.comp_apply, hγ1]) zero_le_one
  rw [localPull_pathLen g henorm f hf hγ] at hbound
  exact (not_lt_of_ge hbound) hlen

omit [FiniteDimensional ℝ F] [T2Space N] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edistOf_le_of_quad_of_localDiffeomorph
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) {c : ℝ} (hc : 0 < c)
    (hu : ∀ x v, h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      c * g.inner x v v)
    (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤
      ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g x y := by
  refine (edistOf_localPullMetric_le h f hf x y).trans ?_
  refine edistOf_le_of_quad g (localPullMetric h f hf) hc ?_ x y
  intro z v
  rw [localPullMetric_inner]
  exact hu z v

end DifferentialGeometry.Geometry.Metric

open MeasureTheory
open scoped Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem pullback_path_integral_eq
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {x y : M} (γ : Path x y) (hγ : CMDiff 1 γ) :
    (∫⁻ t, ENNReal.ofReal (Real.sqrt
      ((Diffeomorph.pullbackMetricCross g Φ).inner (γ t)
        (mfderiv% γ t 1) (mfderiv% γ t 1)))) =
      ∫⁻ t, ENNReal.ofReal (Real.sqrt
        (g.inner ((Path.map γ Φ.continuous) t)
          (mfderiv% (Path.map γ Φ.continuous) t 1)
          (mfderiv% (Path.map γ Φ.continuous) t 1))) := by
  apply lintegral_congr
  intro t
  rw [Diffeomorph.pullbackMetricCross_inner]
  have hΦMD : MDifferentiableAt I J (Φ : M → N) (γ t) :=
    (Φ.contMDiff (γ t)).mdifferentiableAt (by simp)
  have hγMD : MDifferentiableAt _ I (γ : unitInterval → M) t :=
    (hγ t).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t hΦMD hγMD
  change _ = ENNReal.ofReal (Real.sqrt
    (g.inner (Φ (γ t))
      (mfderiv _ J ((Φ : M → N) ∘ (γ : unitInterval → M)) t 1)
      (mfderiv _ J ((Φ : M → N) ∘ (γ : unitInterval → M)) t 1)))
  rw [hcomp]
  rfl

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem riemannianEDistOf_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (x y : M) :
    riemannianEDistOf (I := I) (Diffeomorph.pullbackMetricCross g Φ) x y =
      riemannianEDistOf (I := J) g (Φ x) (Φ y) := by
  rw [edistOf_iInf, edistOf_iInf]
  apply le_antisymm
  · apply le_iInf
    intro δ
    apply le_iInf
    intro hδ
    let γ : Path x y :=
      (Path.map δ Φ.symm.continuous).cast
        (Φ.symm_apply_apply x).symm (Φ.symm_apply_apply y).symm
    have hγ : CMDiff 1 γ := by
      rw [show (γ : unitInterval → M) =
          (Φ.symm : N → M) ∘ (δ : unitInterval → N) by
        exact Path.cast_coe _ _ _]
      exact (Φ.symm.contMDiff.of_le (by norm_num)).comp hδ
    refine iInf_le_of_le γ (iInf_le_of_le hγ ?_)
    rw [pullback_path_integral_eq g Φ γ hγ]
    have hmap : Path.map γ Φ.continuous = δ := by
      apply Path.ext
      funext t
      simp [γ, Path.cast_coe]
    rw [hmap]
  · apply le_iInf
    intro γ
    apply le_iInf
    intro hγ
    let δ : Path (Φ x) (Φ y) := Path.map γ Φ.continuous
    have hδ : CMDiff 1 δ :=
      (Φ.contMDiff.of_le (by norm_num)).comp hγ
    refine iInf_le_of_le δ (iInf_le_of_le hδ ?_)
    exact (pullback_path_integral_eq g Φ γ hγ).symm.le

end DifferentialGeometry
