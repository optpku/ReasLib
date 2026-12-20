/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.Pullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DistancePullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.SpanningComponent
import ReasLib.Geometry.DifferentialGeometry.Topology.StandardModel

/-!
# Spanning disks and changes of target

Composition with a diffeomorphism transports the full class of admissible
parametrizations. The area set and its infimum are then functorial, including
for traces which have no admissible disk.
-/

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem spanningDiskCompetitors_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (γ : freeLoop M) :
    let f : C(M, N) := ⟨Φ, Φ.continuous⟩
    f.comp '' spanningDiskCompetitors (Diffeomorph.pullbackMetricCross g Φ) γ =
      spanningDiskCompetitors g (f.comp γ) := by
  intro f
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨ht, L, hL⟩ := hv
    refine ⟨?_, L, fun z w ↦ ?_⟩
    · exact congrArg (fun δ : freeLoop M ↦ f.comp δ) ht
    · change riemannianEDistOf g (Φ (v z)) (Φ (v w)) ≤ _
      simpa only [riemannianEDistOf_pullbackMetricCross] using hL z w
  · rintro ⟨ht, L, hL⟩
    let v := (⟨Φ.symm, Φ.symm.continuous⟩ : C(N, M)).comp u
    have he : f.comp v = u := ContinuousMap.ext fun z ↦ Φ.apply_symm_apply (u z)
    refine ⟨v, ⟨?_, L, fun z w ↦ ?_⟩, he⟩
    · apply ContinuousMap.ext
      intro θ
      apply Φ.injective
      exact (congrArg (fun w : C(closedDisk, N) ↦ w (diskBoundary θ)) he).trans
        (congrArg (fun δ : freeLoop N ↦ δ θ) ht)
    · rw [riemannianEDistOf_pullbackMetricCross]
      change riemannianEDistOf g ((f.comp v) z) ((f.comp v) w) ≤ _
      rw [he]
      exact hL z w

theorem spanningDiskAreas_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (γ : freeLoop M) :
    spanningDiskAreas (Diffeomorph.pullbackMetricCross g Φ) γ =
      spanningDiskAreas g ((⟨Φ, Φ.continuous⟩ : C(M, N)).comp γ) := by
  unfold spanningDiskAreas
  rw [← spanningDiskCompetitors_pullbackMetricCross, Set.image_image]
  exact congrArg (fun a : C(closedDisk, M) → ℝ ↦
    a '' spanningDiskCompetitors (Diffeomorph.pullbackMetricCross g Φ) γ)
      (funext fun u ↦ riemannianDiskArea_pullbackMetricCross g Φ u)

theorem leastSpanningArea_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (γ : freeLoop M) :
    leastSpanningArea (Diffeomorph.pullbackMetricCross g Φ) γ =
      leastSpanningArea g ((⟨Φ, Φ.continuous⟩ : C(M, N)).comp γ) :=
  congrArg sInf (spanningDiskAreas_pullbackMetricCross g Φ γ)

theorem spanningDiskCompetitors_nonempty_of_boundaryless [I.Boundaryless] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {γ : freeLoop M} {L : ℝ≥0}
    (hL : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t)
    (hctr : γ.Nullhomotopic) : (spanningDiskCompetitors g γ).Nonempty := by
  let c : Geometry.Topology.StandardModelCopy I M E :=
    Geometry.Topology.standardModelCopy (I := I) (M := M)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : TopologicalSpace c.Q := c.topos
  let _ : ChartedSpace E c.Q := c.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ c.Q := c.mfld
  let _ : T2Space c.Q := c.t2
  have _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have _ : T3Space c.Q := inferInstance
  let Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    Diffeomorph.pullbackMetricCross g Φ.symm
  let Φc : C(M, c.Q) := ⟨fun x => Φ x, Φ.continuous⟩
  let γ' : DifferentialGeometry.Topology.freeLoop c.Q := Φc.comp γ
  have hdist (x y : c.Q) :
      riemannianEDistOf g' x y = riemannianEDistOf g (Φ.symm x) (Φ.symm y) :=
    DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g Φ.symm x y
  have hγ' : ∀ s t, riemannianEDistOf g' (γ' s) (γ' t) ≤ (L : ℝ≥0∞) * edist s t := by
    intro s t
    rw [hdist]
    simpa only [γ', Φc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Φ,
      Diffeomorph.symm_apply_apply] using hL s t
  have hnullγ : γ.Nullhomotopic := hctr
  have hnull' : γ'.Nullhomotopic := hnullγ.comp_right Φc

  have h := (spanningDiskCompetitors_nonempty_of_compact g' hγ' hnull').image
    (⟨Φ.symm, Φ.symm.continuous⟩ : C(c.Q, M)).comp
  rw [spanningDiskCompetitors_pullbackMetricCross] at h
  have he : (⟨Φ.symm, Φ.symm.continuous⟩ : C(c.Q, M)).comp γ' = γ :=
    ContinuousMap.ext fun θ ↦ Φ.symm_apply_apply (γ θ)
  rwa [he] at h

end DifferentialGeometry.Geometry
