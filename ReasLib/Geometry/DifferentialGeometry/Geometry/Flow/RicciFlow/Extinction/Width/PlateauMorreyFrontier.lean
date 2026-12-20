/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonIntegrability
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauFluxComparison
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonVariation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.HomogeneousRegularityBridge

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

omit hT2 hCompact hBoundary hSigma in
structure PlateauSpanningFrontier (g : SmoothRiemannianMetric I Q)
    (gamma : DifferentialGeometry.Topology.freeLoop Q) where
  disk : SmoothDisk (I := I) (Q := Q)
  sigma : SmoothWeaklyMonotoneCircleMap
  trace : ∀ theta, disk.map (diskBoundary theta) = gamma (sigma.map theta)
  conformal : disk.IsConformal g
  harmonic : disk.IsHarmonic g
  minimizing : ∀ v : Geometry.DiskCompetitor g gamma, Geometry.riemannianDiskArea g disk.map ≤ Geometry.riemannianDiskArea g v.1.map

variable {D : RealTimeInterval} {a b : ℝ}

omit hSigma in
theorem rfs_plateau_upper_comparison_of_frontiers
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (F : PlateauSpanningFrontier (W.family.metric t₀) (gamma t₀).toContinuousLoop)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (V : TransportedAreaFirstVariation W t₀ ht₀ F.disk Phi hid) :
    PlateauUpperComparison W t₀ gamma F.disk Phi hid := by
  exact PlateauUpperComparison.of_firstVariation W t₀ ht₀ gamma hgamma hctr
    F.disk F.sigma F.trace F.conformal F.minimizing Phi hid hboundary V

omit hBoundary hT2 hCompact hSigma in
theorem slope_le_add_of_upper_bound
    {S L : ℝ → ℝ} {t₀ variation upper : ℝ} {a b : ℝ} (ht₀ : t₀ ∈ Ico a b)
    (hderiv : HasDerivWithinAt S variation (Icc a b) t₀) (hvar : variation ≤ upper)
    (hle : ∀ t ∈ Icc a b, L t ≤ S t) (heq : L t₀ = S t₀) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
      (L (t₀ + h) - L t₀) / h ≤ upper + epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hdelta'⟩ :=
    slope_le_add_of_derivWithin_of_upper_contact ht₀ hderiv hle heq
      (epsilon / 2) (by linarith)
  refine ⟨delta, hdelta, fun h hh hb => ?_⟩
  have h := hdelta' h hh hb
  have hhalf : variation + epsilon / 2 ≤ upper + epsilon := by linarith
  linarith

omit hSigma in
theorem plateau_upper_slope_bound_of_frontiers
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (F : PlateauSpanningFrontier (W.family.metric t₀) (gamma t₀).toContinuousLoop)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (V : TransportedAreaFirstVariation W t₀ ht₀ F.disk Phi hid) {upper : ℝ}
    (hupper : (1 / 2 : ℝ) *
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          Geometry.diskExtension (F.disk.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        F.disk.boundaryFlux (W.family.metric t₀)
          (F.disk.isotopyVelocity Phi (Icc a b) t₀ hid) ≤ upper) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
      (leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
        leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
          upper + epsilon := by
  have hmain := rfs_plateau_upper_comparison_of_frontiers W t₀ ht₀ gamma hgamma hemb himm hctr
    F Phi hPhi hid hboundary V
  exact slope_le_add_of_upper_bound ht₀ hmain.hasDerivWithinAt hupper
    hmain.area_le hmain.contact

omit hSigma in
theorem rfs_plateau_upper_comparison_of_plateauSpanningFrontier
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (F : PlateauSpanningFrontier (W.family.metric t₀) (gamma t₀).toContinuousLoop)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    PlateauUpperComparison W t₀ gamma F.disk Phi hid := by
  exact PlateauUpperComparison.of_minimizingCompetitor W t₀ ⟨ht₀.1.le, ht₀.2⟩ gamma hgamma
    hctr F.disk F.sigma F.trace F.conformal F.harmonic F.minimizing Phi hPhi hid hboundary

omit hSigma in
theorem plateau_upper_slope_bound_of_plateauSpanningFrontier
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : ContinuousMap.Nullhomotopic (gamma t₀).toContinuousLoop)
    (F : PlateauSpanningFrontier (W.family.metric t₀) (gamma t₀).toContinuousLoop)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    {upper : ℝ}
    (hupper : (1 / 2 : ℝ) *
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          Geometry.diskExtension (F.disk.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        F.disk.boundaryFlux (W.family.metric t₀)
          (F.disk.isotopyVelocity Phi (Icc a b) t₀ hid) ≤ upper) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
      (leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
        leastSpanningAreaAlong W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
          upper + epsilon := by
  have hmain := rfs_plateau_upper_comparison_of_plateauSpanningFrontier W t₀ ht₀ gamma hgamma
    hemb himm hctr F Phi hPhi hid hboundary
  exact slope_le_add_of_upper_bound ⟨ht₀.1.le, ht₀.2⟩ hmain.hasDerivWithinAt hupper
    hmain.area_le hmain.contact

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem density_family_at_constantDiskCompetitor (g : SmoothRiemannianMetric I Q) (q : Q) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = DifferentialGeometry.Topology.FreeLoop.constants q theta) ∧
        Tendsto (fun j => Geometry.riemannianDiskArea g (w j).map) atTop
          (𝓝 (Geometry.riemannianDiskArea g (constantDiskCompetitor g q).1.map)) := by
  simpa only [constantDiskCompetitor] using
    exists_smoothDiskApproximation_of_constant (I := I) (Q := Q) g q

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem minimizing_disk_area_le_constant_competitor (g : SmoothRiemannianMetric I Q) (q : Q)
    (v : Geometry.DiskCompetitor g (DifferentialGeometry.Topology.FreeLoop.constants q)) :
    Geometry.riemannianDiskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) ≤ Geometry.riemannianDiskArea g v.1.map :=
  diskArea_const_le_diskCompetitor g q v

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
def SmoothWeaklyMonotoneCircleMap.id : SmoothWeaklyMonotoneCircleMap where
  map := ContinuousMap.id Surgery.Topology.Circle
  lift := fun t => t
  smooth_lift := contDiff_id
  monotone_lift := monotone_id
  increment := fun _ => rfl
  lift_eq := fun _ => rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] hT2 hCompact hBoundary hSigma in
theorem SmoothDisk.const_trace (q : Q) (sigma : SmoothWeaklyMonotoneCircleMap) :
    ∀ theta, (SmoothDisk.const (I := I) (Q := Q) q).map (diskBoundary theta) =
      DifferentialGeometry.Topology.FreeLoop.constants q (sigma.map theta) := by
  intro theta
  simp only [SmoothDisk.const]
  rfl

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem SmoothDisk.const_isConformal (g : SmoothRiemannianMetric I Q) (q : Q) :
    (SmoothDisk.const (I := I) (Q := Q) q).IsConformal g := by
  have hmap : Geometry.diskExtension (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) = fun _ => q := rfl
  intro z
  have hzero (v : ℂ) : (SmoothDisk.const (I := I) (Q := Q) q).differential z v = 0 := by
    rw [SmoothDisk.differential, hmap]
    exact congrArg (fun (L : ℂ →L[ℝ] TangentSpace I q) => L v)
      (mfderivWithin_const (𝕜 := ℝ) (E := ℂ) (H := ℂ) (I := 𝓘(ℝ, ℂ)) (M := ℂ)
        (E' := E) (H' := H) (I' := I) (M' := Q) (s := Metric.closedBall (0 : ℂ) 1)
        (x := (z : ℂ)) (c := q))
  rw [hzero 1, hzero Complex.I]
  simp

theorem transportedAreaFirstVariation_refl
    (W : SmoothMetricWindow (I := I) (M := Q) D a b) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (u : SmoothDisk (I := I) (Q := Q)) (hconf : u.IsConformal (W.family.metric t₀)) :
    TransportedAreaFirstVariation W t₀ ht₀ u (fun _ => Diffeomorph.refl I Q ∞)
      (fun _ => rfl) := by
  classical
  let c : Topology.StandardModelCopy I Q E :=
    Topology.standardModelCopy (I := I) (M := Q) (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1, ht₀.2.le⟩)
  have hderivAt' := (SmoothDisk.hasDerivAt_diskArea_metricFamily_of_uniqueDiffWithinAt
    (hG := W.smooth) c u W.family.metric (Icc a b) hreg
    (uniqueDiffOn_Icc (ht₀.1.trans_lt ht₀.2) _ ⟨ht₀.1, ht₀.2.le⟩) hconf).2
  have hV : u.isotopyVelocity (fun _ => Diffeomorph.refl I Q ∞) (Icc a b) t₀
      (fun _ => rfl) = fun _ => 0 := by
    funext z
    change mfderivWithin 𝓘(ℝ, ℝ) I
      (fun t : ℝ => (Diffeomorph.refl I Q ∞) (u.map z)) (Icc a b) t₀ 1 = 0
    have hc : (fun t : ℝ => (Diffeomorph.refl I Q ∞) (u.map z)) = fun _ => u.map z := by
      funext t
      simp [Diffeomorph.coe_refl]
    have h0 : mfderivWithin 𝓘(ℝ, ℝ) I (fun _ : ℝ => u.map z) (Icc a b) t₀ = 0 :=
      mfderivWithin_const (𝕜 := ℝ) (E := ℝ) (H := ℝ) (I := 𝓘(ℝ, ℝ)) (M := ℝ)
        (E' := E) (H' := H) (I' := I) (M' := Q) (s := Icc a b) (x := t₀) (c := u.map z)
    rw [hc, h0]
    rfl
  have hflux : u.boundaryFluxDensity (W.family.metric t₀)
      (u.isotopyVelocity (fun _ => Diffeomorph.refl I Q ∞) (Icc a b) t₀ (fun _ => rfl)) =
      fun _ => 0 := by
    funext x
    simp only [SmoothDisk.boundaryFluxDensity, hV]
    simp
  have hfluxzero : u.boundaryFlux (W.family.metric t₀)
      (u.isotopyVelocity (fun _ => Diffeomorph.refl I Q ∞) (Icc a b) t₀ (fun _ => rfl)) = 0 := by
    rw [SmoothDisk.boundaryFlux, hflux]
    simp
  have htrans : u.transportedArea W.family.metric (fun _ => Diffeomorph.refl I Q ∞) =
      fun t : ℝ => Geometry.riemannianDiskArea (W.family.metric t) u.map := by
    funext t
    rw [SmoothDisk.transportedArea]
    exact congrArg (fun f : closedDisk → Q => Geometry.riemannianDiskArea (W.family.metric t) f)
      (funext fun z => by
        simp [Diffeomorph.coe_refl])
  refine ⟨?_, ?_⟩
  · rw [hflux]
    exact IntervalIntegrable.zero
  · erw [htrans, SmoothDisk.areaVariation, hfluxzero, sub_zero]
    exact hderivAt'.hasDerivWithinAt

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
