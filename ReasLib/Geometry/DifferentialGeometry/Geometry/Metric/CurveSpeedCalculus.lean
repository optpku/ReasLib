/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.Cross
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Lipschitz.CompactSourceCurves

noncomputable section

open Set Function Manifold Bundle DifferentialGeometry MeasureTheory
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def riemannianCurveSpeed (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))

theorem riemannianCurveSpeed_nonneg (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (t : ℝ) : 0 ≤ riemannianCurveSpeed g γ t := Real.sqrt_nonneg _

theorem riemannianCurveSpeed_pullbackMetricCross
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [FiniteDimensional ℝ E] [T2Space M] (g : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (γ : ℝ → M) (t : ℝ) :
    riemannianCurveSpeed (Diffeomorph.pullbackMetricCross g Φ) γ t =
      riemannianCurveSpeed g (fun x ↦ Φ (γ x)) t := by
  rw [riemannianCurveSpeed, Diffeomorph.pullbackMetricCross_inner_mfderiv (K := 𝓘(ℝ, ℝ)) g Φ γ t (1 : ℝ) (1 : ℝ)]
  rfl

set_option backward.isDefEq.respectTransparency false in

theorem riemannianCurveSpeed_comp (g : SmoothRiemannianMetric I M)
    {r : V → M} {v : ℝ → V} {t : ℝ}
    (hr : MDifferentiableAt 𝓘(ℝ, V) I r (v t)) (hv : DifferentiableAt ℝ v t) :
    riemannianCurveSpeed g (r ∘ v) t = Real.sqrt (g.inner (r (v t))
      (mfderiv 𝓘(ℝ, V) I r (v t) (deriv v t))
      (mfderiv 𝓘(ℝ, V) I r (v t) (deriv v t))) := by
  have hD := mfderiv_comp t hr hv.mdifferentiableAt
  have hDv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ) = deriv v t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := v) (x := t)
  unfold riemannianCurveSpeed
  rw [hD]
  change Real.sqrt (g.inner (r (v t))
    (mfderiv 𝓘(ℝ, V) I r (v t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ)))
    (mfderiv 𝓘(ℝ, V) I r (v t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ)))) = _
  rw [hDv]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Mathlib's path length for the given explicit Riemannian metric. -/
def riemannianCurveELength (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength I γ a b

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem riemannianCurveELength_eq_lintegral (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveELength g γ a b =
      ∫⁻ t in Icc a b, ENNReal.ofReal (riemannianCurveSpeed g γ t) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength I γ a b = _
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr_ae
  filter_upwards [] with t
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

theorem riemannianCurveELength_le (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {C : ℝ≥0} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, riemannianCurveSpeed g γ t ≤ C) :
    riemannianCurveELength g γ a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  rw [riemannianCurveELength_eq_lintegral]
  calc
    (∫⁻ t in Icc a b, ENNReal.ofReal (riemannianCurveSpeed g γ t)) ≤
        ∫⁻ _t in Icc a b, (C : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h t ht)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem riemannianCurveELength_eq_pathELength (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveELength g γ a b =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        Manifold.pathELength I γ a b) := rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_le_of_curveSpeed_le (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) {a b L : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) (hab : a ≤ b)
    (hL : ∀ t ∈ Icc a b, riemannianCurveSpeed g γ t ≤ L) :
    riemannianEDistOf g (γ a) (γ b) ≤ ENNReal.ofReal L * ENNReal.ofReal (b - a) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine (Manifold.riemannianEDist_le_pathELength (I := I) hγ rfl rfl hab).trans ?_
  change riemannianCurveELength g γ a b ≤ _
  exact
    riemannianCurveELength_le (C := L.toNNReal) g (γ := γ) (a := a) (b := b)
      (fun t ht ↦ (hL t ht).trans (Real.le_coe_toNNReal L))

end DifferentialGeometry.Geometry
