/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaComposition

noncomputable section

open Set Function ContinuousMap Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metric_upper_lipschitz (g h : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ c * g.inner x v v)
    (x y : M) : riemannianEDistOf h x y ≤
      ENNReal.ofNNReal ⟨Real.sqrt c, Real.sqrt_nonneg c⟩ * riemannianEDistOf g x y := by
  simpa only [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg c)] using!
    edistOf_le_of_quad g h hc hgh x y

theorem spanningDiskCompetitors_subset_of_metric_upper
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hgh : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ c * g.inner x v v)
    (γ : freeLoop M) : spanningDiskCompetitors g γ ⊆ spanningDiskCompetitors h γ := by
  rintro u ⟨ht, C, hC⟩
  let B : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  refine ⟨ht, B * C, ?_⟩
  simpa only [Function.comp_def, id_eq] using!
    riemannian_lipschitz_comp g h (f := id) (L := B) hC (metric_upper_lipschitz g h hc hgh)

theorem metric_lower_inverse_upper
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hgh : ∀ (x : M) (v : TangentSpace I x), c * g.inner x v v ≤ h.inner x v v)
    (x : M) (v : TangentSpace I x) : g.inner x v v ≤ c⁻¹ * h.inner x v v := by
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hgh x v)

theorem spanningDiskCompetitors_eq_of_metric_bounds
    (g h : SmoothRiemannianMetric I M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ (x : M) (v : TangentSpace I x), a * g.inner x v v ≤ h.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ b * g.inner x v v)
    (γ : freeLoop M) : spanningDiskCompetitors g γ = spanningDiskCompetitors h γ :=
  Subset.antisymm (spanningDiskCompetitors_subset_of_metric_upper g h hb hhi γ)
    (spanningDiskCompetitors_subset_of_metric_upper h g (inv_pos.mpr ha)
      (metric_lower_inverse_upper g h ha hlo) γ)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T3Space M]

theorem leastSpanningArea_metric_upper (g h : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c)
    (hgh : ∀ x (v : TangentSpace I x), h.inner x v v ≤ c * g.inner x v v)
    {γ : freeLoop M} (hne : (spanningDiskAreas g γ).Nonempty) :
    leastSpanningArea h γ ≤ c * leastSpanningArea g γ := by
  have hb := leastSpanningArea_postcompose_le g h (ContinuousMap.id M)
    (metric_upper_lipschitz g h hc hgh) hne
  change leastSpanningArea h γ ≤ (Real.sqrt c) ^ 2 * leastSpanningArea g γ at hb
  rwa [Real.sq_sqrt hc.le] at hb

/-- Two-sided bounds preserve the entire class of fillings. Hence this comparison
also applies to a loop without a filling. -/
theorem leastSpanningArea_metric_bounds (g h : SmoothRiemannianMetric I M)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ x (v : TangentSpace I x), a * g.inner x v v ≤ h.inner x v v)
    (hhi : ∀ x (v : TangentSpace I x), h.inner x v v ≤ b * g.inner x v v)
    (γ : freeLoop M) :
    a * leastSpanningArea g γ ≤ leastSpanningArea h γ ∧
      leastSpanningArea h γ ≤ b * leastSpanningArea g γ := by
  have heq := spanningDiskCompetitors_eq_of_metric_bounds g h ha hb hlo hhi γ
  rcases (spanningDiskCompetitors g γ).eq_empty_or_nonempty with h₀ | hne
  · simp [leastSpanningArea, spanningDiskAreas, ← heq, h₀]
  refine ⟨?_, leastSpanningArea_metric_upper g h hb hhi (hne.image _)⟩
  rw [heq] at hne
  have hl := leastSpanningArea_metric_upper h g (inv_pos.mpr ha)
    (metric_lower_inverse_upper g h ha hlo) (hne.image _)
  exact (le_inv_mul_iff₀ ha).mp hl

theorem leastSpanningArea_scale (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (γ : freeLoop M) :
    leastSpanningArea (scaleMetric c hc g) γ = c * leastSpanningArea g γ := by
  obtain ⟨hl, hu⟩ := leastSpanningArea_metric_bounds g (scaleMetric c hc g) hc hc
    (fun x v ↦ by simp only [scaleMetric_inner, le_refl])
    (fun x v ↦ by simp only [scaleMetric_inner, le_refl]) γ
  exact le_antisymm hu hl

theorem leastSpanningArea_metric_relative_error
    (g h : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hlo : ∀ x (v : TangentSpace I x), (1 - δ) * g.inner x v v ≤ h.inner x v v)
    (hhi : ∀ x (v : TangentSpace I x), h.inner x v v ≤ (1 + δ) * g.inner x v v)
    (γ : freeLoop M) :
    |leastSpanningArea h γ - leastSpanningArea g γ| ≤ δ * leastSpanningArea g γ := by
  obtain ⟨hl, hu⟩ := leastSpanningArea_metric_bounds g h (sub_pos.mpr hδ1)
    (by positivity : 0 < 1 + δ) hlo hhi γ
  rw [abs_le]
  constructor <;> linarith

end DifferentialGeometry.Geometry
