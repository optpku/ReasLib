/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.DiskVariation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.DiskVariationBoundaryFlux
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LeastAreaAttainment
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DistancePullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound

noncomputable section

open DifferentialGeometry.Topology (closedDisk diskBoundary)

open DifferentialGeometry.Geometry (leastSpanningAreaAlong)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit hBoundary hSigma in
theorem exists_edistOf_diffeomorph_le
    (g : SmoothRiemannianMetric I Q) (Phi : Q ≃ₘ⟮I, I⟯ Q) :
    ∃ L : ℝ≥0, ∀ x y : Q,
      riemannianEDistOf g (Phi x) (Phi y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
  obtain ⟨c, hc, hlow⟩ := DifferentialGeometry.metric_lower_on (I := I) (M := Q)
    (K := Set.univ) isCompact_univ g (Diffeomorph.pullbackMetricCross g Phi)
  have hquad : ∀ x (v : TangentSpace I x),
      g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v) ≤
        c⁻¹ * g.inner x v v := by
    intro x v
    have h1 : c * g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v) ≤
        g.inner x v v := by
      have h := hlow x (Set.mem_univ x) v
      rwa [Diffeomorph.pullbackMetricCross_inner] at h
    calc g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v)
        = c⁻¹ * (c * g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v)) := by
          field_simp
      _ ≤ c⁻¹ * g.inner x v v := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  refine ⟨Real.toNNReal (Real.sqrt c⁻¹), fun x y => ?_⟩
  have h := Metric.edistOf_le_of_quad_of_localDiffeomorph g g Phi Phi.isLocalDiffeomorph
    (inv_pos.mpr hc) hquad x y
  rw [← ENNReal.ofNNReal_toNNReal (Real.sqrt c⁻¹)] at h
  exact h

omit hSigma in
theorem SmoothDisk.exists_lipschitz_postcompose_diffeomorph
    (g : SmoothRiemannianMetric I Q) (u : SmoothDisk (I := I) (Q := Q))
    (Phi : Q ≃ₘ⟮I, I⟯ Q) :
    ∃ w : Geometry.LipschitzDisk g,
      w.map = (⟨fun x => Phi x, Phi.continuous⟩ : C(Q, Q)).comp u.map := by
  obtain ⟨L, hL⟩ := exists_edistOf_diffeomorph_le g Phi
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  refine ⟨Geometry.LipschitzDisk.postcompose g g ⟨fun x => Phi x, Phi.continuous⟩ L hL ulip, ?_⟩
  simp only [Geometry.LipschitzDisk.postcompose]
  rw [hulip]

variable {D : RealTimeInterval} {a b : ℝ}

omit hSigma in
theorem loopFamilyLeastArea_transportedArea_le
    (W : SmoothMetricWindow (I := I) (M := Q) D a b) (t₀ : ℝ)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) =
      (gamma t₀).toContinuousLoop (sigma.map theta))
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta,
      Phi t ((gamma t₀).toContinuousLoop theta) = (gamma t).toContinuousLoop theta)
    (t : ℝ) (ht : t ∈ Icc a b) :
    leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
      u.transportedArea W.family.metric Phi t := by
  have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift (gamma t).toContinuousLoop) := by
    have h := CurveMap.space_slice_contMDiffOn
      (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t ht
    rwa [contMDiffOn_univ] at h
  let γt : RegularLoop I Q := regularLoopSlice (fun v => (gamma v).toContinuousLoop) hgamma t ht
  obtain ⟨L, hL⟩ := exists_edistOf_diffeomorph_le (W.family.metric t) (Phi t)
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz (W.family.metric t)
  let f : C(Q, Q) := ⟨fun x => Phi t x, (Phi t).continuous⟩
  let w : Geometry.LipschitzDisk (W.family.metric t) :=
    Geometry.LipschitzDisk.postcompose (W.family.metric t) (W.family.metric t) f L hL ulip
  have htracew : ∀ theta, w.map (diskBoundary theta) = γt.toContinuousLoop (sigma.map theta) := by
    intro theta
    have hu : ulip.map (diskBoundary theta) = u.map (diskBoundary theta) := by rw [hulip]
    change Phi t (ulip.map (diskBoundary theta)) = (gamma t).toContinuousLoop (sigma.map theta)
    rw [hu, htrace theta, hboundary t ht (sigma.map theta)]
  obtain ⟨v, hv⟩ := zero_area_trace_annulus (W.family.metric t) γt hγtsmooth sigma w htracew
  have hle : sInf (Geometry.spanningDiskAreas (W.family.metric t) ((gamma t).toContinuousLoop)) ≤
      Geometry.riemannianDiskArea (W.family.metric t) v.1.map :=
    v.leastSpanningArea_le
  rw [hv] at hle
  refine hle.trans_eq ?_
  rw [SmoothDisk.transportedArea]
  congr 1
  funext z
  have hu : ulip.map z = u.map z := by rw [hulip]
  change f (ulip.map z) = Phi t (u.map z)
  rw [hu]
  rfl

omit hBoundary hT2 hCompact hSigma in
theorem slope_le_add_of_derivWithin_of_upper_contact
    {F L : ℝ → ℝ} {t₀ variation : ℝ} {a b : ℝ} (ht₀ : t₀ ∈ Ico a b)
    (hderiv : HasDerivWithinAt F variation (Icc a b) t₀)
    (hle : ∀ t ∈ Icc a b, L t ≤ F t) (heq : L t₀ = F t₀) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
      (L (t₀ + h) - L t₀) / h ≤ variation + epsilon := by
  intro epsilon hepsilon
  have hb : t₀ < b := ht₀.2
  have hslope : Tendsto (fun s => slope F t₀ s) (𝓝[>] t₀) (𝓝 variation) := by
    have h1 : Tendsto (slope F t₀) (𝓝[Icc a b \ {t₀}] t₀) (𝓝 variation) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    refine h1.mono_left ?_
    rw [nhdsWithin_le_iff]
    have hmem : (Ioi t₀ ∩ Iio b) ∈ 𝓝[>] t₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hb))
    refine Filter.mem_of_superset hmem ?_
    intro s hs
    exact ⟨⟨le_trans ht₀.1 hs.1.le, hs.2.le⟩, ne_of_gt hs.1⟩
  obtain ⟨delta, hdelta, hdelta'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope epsilon hepsilon
  refine ⟨delta, hdelta, fun h hh hb' => ?_⟩
  have hpos : 0 < h := hh.1
  have hmem : t₀ + h ∈ Ioi t₀ := by simpa using hpos
  have hdist : dist (t₀ + h) t₀ < delta := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
    exact hh.2
  have hlt : slope F t₀ (t₀ + h) < variation + epsilon := by
    have h := hdelta' hmem hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hsl : slope F t₀ (t₀ + h) = (F (t₀ + h) - F t₀) / h := by
    rw [slope_def_field, add_sub_cancel_left]
  rw [hsl] at hlt
  have hnum : L (t₀ + h) ≤ F (t₀ + h) := hle (t₀ + h) ⟨by linarith [ht₀.1, hpos.le], hb'⟩
  have hdiv : (L (t₀ + h) - L t₀) / h ≤ (F (t₀ + h) - F t₀) / h := by
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [heq]
    linarith
  exact hdiv.trans hlt.le

/-- Infinitesimal area change along the ambient isotopy, including the boundary term. -/
def SmoothDisk.areaVariation (u : SmoothDisk (I := I) (Q := Q))
    (g : ℝ → SmoothRiemannianMetric I Q) (s : Set ℝ) (t₀ : ℝ)
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q) : ℝ :=
  (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
    Geometry.diskExtension (u.metricVariationDensity g s t₀) z) -
    u.boundaryFlux (g t₀) (u.isotopyVelocity Phi s t₀ hid)

/-- The transported disk gives a differentiable upper bound on the least spanning area
which agrees with it at the base time. -/
structure PlateauUpperComparison (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (gamma : ℝ → RegularLoop I Q) (u : SmoothDisk (I := I) (Q := Q))
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q) : Prop where
  metric_integrable : IntegrableOn
    (Geometry.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀))
    (Metric.closedBall (0 : ℂ) 1)
  flux_integrable : IntervalIntegrable
    (u.boundaryFluxDensity (W.family.metric t₀)
      (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1
  area_le : ∀ t ∈ Icc a b,
    leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
      u.transportedArea W.family.metric Phi t
  contact : leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
    u.transportedArea W.family.metric Phi t₀
  hasDerivWithinAt : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
    (u.areaVariation W.family.metric (Icc a b) t₀ Phi hid) (Icc a b) t₀

omit hBoundary hT2 hCompact hSigma in
theorem PlateauUpperComparison.slope_le
    {W : SmoothMetricWindow (I := I) (M := Q) D a b}
    {t₀ : ℝ} {gamma : ℝ → RegularLoop I Q} {u : SmoothDisk (I := I) (Q := Q)}
    {Phi : ℝ → Diffeomorph I I Q Q ∞} {hid : ∀ q, Phi t₀ q = q}
    (h : PlateauUpperComparison W t₀ gamma u Phi hid) (ht₀ : t₀ ∈ Ico a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, t₀ + r ≤ b →
      (leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + r) -
        leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / r ≤
          u.areaVariation W.family.metric (Icc a b) t₀ Phi hid + ε :=
  slope_le_add_of_derivWithin_of_upper_contact ht₀ h.hasDerivWithinAt h.area_le h.contact

omit hBoundary hT2 hCompact in
def SmoothDisk.const (q : Q) : SmoothDisk (I := I) (Q := Q) where
  map := ⟨fun _ => q, continuous_const⟩
  smooth z := ⟨{
    map := fun _ => q
    domain := Set.univ
    isOpen_domain := isOpen_univ
    mem_domain := Set.mem_univ z
    smooth := contMDiffOn_const
    agrees := fun _ _ => rfl }⟩

omit [FiniteDimensional ℝ E] hBoundary hT2 hCompact hSigma in
theorem exists_smoothDiskApproximation_of_trace
    (g : SmoothRiemannianMetric I Q) (gamma : RegularLoop I Q)
    (u : SmoothDisk (I := I) (Q := Q))
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop theta) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = gamma.toContinuousLoop theta) ∧
        Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop (𝓝 (Geometry.riemannianDiskArea g u.map)) :=
  ⟨fun _ => u, fun _ theta => htrace theta, tendsto_const_nhds⟩

omit [FiniteDimensional ℝ E] hBoundary hT2 hCompact hSigma in
theorem exists_smoothDiskApproximation_of_constant
    (g : SmoothRiemannianMetric I Q) (q : Q) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = DifferentialGeometry.Topology.FreeLoop.constants q theta) ∧
        Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop
          (𝓝 (Geometry.riemannianDiskArea g (constantLipschitzDisk g q).map)) := by
  refine ⟨fun _ => SmoothDisk.const (I := I) (Q := Q) q, ?_, ?_⟩
  · intro j theta
    simp only [SmoothDisk.const]
    rfl
  · have hconst : Geometry.riemannianDiskArea g (fun _ : closedDisk => q) = 0 := Geometry.riemannianDiskArea_const g q
    have h1 : Geometry.riemannianDiskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) = 0 := by
      rw [show (⇑(SmoothDisk.const (I := I) (Q := Q) q).map : closedDisk → Q) =
        (fun _ : closedDisk => q) from rfl]
      exact hconst
    have h2 : Geometry.riemannianDiskArea g (⇑(constantLipschitzDisk g q).map) = 0 := by
      have hfun : (⇑(constantLipschitzDisk g q).map : closedDisk → Q) = fun _ : closedDisk => q := by
        funext z
        rfl
      rw [hfun]
      exact hconst
    change Tendsto (fun _ : ℕ => Geometry.riemannianDiskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map))
      atTop (𝓝 (Geometry.riemannianDiskArea g (⇑(constantLipschitzDisk g q).map)))
    rw [h1, h2]
    exact tendsto_const_nhds

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
