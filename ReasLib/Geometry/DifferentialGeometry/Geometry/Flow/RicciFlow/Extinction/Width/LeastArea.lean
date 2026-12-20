/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.ShortFamilyContraction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.SpanningArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaWeakBoundary
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaHomeomorphism
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.ShortLoopFilling
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DistancePullback
import ReasLib.Geometry.DifferentialGeometry.Topology.StandardModel

noncomputable section

open DifferentialGeometry.Topology (diskBoundary)

universe uK

open Bundle Manifold Set MeasureTheory Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [finiteDimensionalE : FiniteDimensional ℝ E] [boundarylessI : I.Boundaryless]
  [t2Q : T2Space Q] [compactQ : CompactSpace Q]

theorem competitorAreas_nonempty (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ) :
    (Geometry.spanningDiskAreas g γ).Nonempty := by
  obtain ⟨u⟩ := rfs_disk_competitor_exists g γ hctr hlip
  exact ⟨_, u.1.map, u.mem, rfl⟩

def regularLeastArea (g : SmoothRiemannianMetric I Q)
    (γ : ContractibleRegularLoop (I := I) (Q := Q)) : ℝ :=
  Geometry.leastSpanningArea g γ.1.toContinuousLoop

omit finiteDimensionalE boundarylessI compactQ t2Q in
theorem regularLeastArea_nonneg (g : SmoothRiemannianMetric I Q)
    (γ : ContractibleRegularLoop (I := I) (Q := Q)) : 0 ≤ regularLeastArea g γ :=
  Geometry.leastSpanningArea_nonneg g _

theorem leastArea_le_add_of_disk_attachment (g : SmoothRiemannianMetric I Q)
    (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q)
    (hctr₀ : ContinuousMap.Nullhomotopic γ₀)
    (hlip₀ : IsLipschitzLoop g γ₀)
    (A : LipschitzAnnulus g)
    (hattach : ∀ u : Geometry.DiskCompetitor g γ₀, ∃ v : Geometry.DiskCompetitor g γ₁,
      Geometry.riemannianDiskArea g v.1.map = Geometry.riemannianDiskArea g u.1.map + annulusArea g A.map) :
    Geometry.leastSpanningArea g γ₁ ≤ Geometry.leastSpanningArea g γ₀ + annulusArea g A.map := by
  rw [← one_mul (Geometry.leastSpanningArea g γ₀)]
  apply Geometry.le_mul_leastSpanningArea_add (competitorAreas_nonempty g γ₀ hctr₀ hlip₀) zero_le_one
  intro u
  obtain ⟨v, hv⟩ := hattach u
  rw [one_mul]
  exact v.leastSpanningArea_le.trans_eq hv

abbrev standardModelLoop (c : Geometry.Topology.StandardModelCopy I Q E)
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.freeLoop Q)
    (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ) :
    Geometry.lipschitzContractibleLoop (Diffeomorph.pullbackMetricCross g c.equiv.symm) :=
  ⟨⟨DifferentialGeometry.Topology.FreeLoop.postcompose (⟨c.equiv, c.equiv.continuous⟩ : C(Q, c.Q)) γ,
      hctr.comp_right (⟨c.equiv, c.equiv.continuous⟩ : C(Q, c.Q))⟩, by
    obtain ⟨L, hL⟩ := hlip
    refine ⟨L, fun x y => ?_⟩
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
    simpa only [DifferentialGeometry.Topology.FreeLoop.postcompose_apply, ContinuousMap.coe_mk,
      Diffeomorph.symm_apply_apply] using hL x y⟩

omit boundarylessI compactQ t2Q in
private theorem leastArea_eq_leastSpanningArea_standardModelCopy
    (c : Geometry.Topology.StandardModelCopy I Q E)
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.freeLoop Q)
    (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ) :
    Geometry.leastSpanningArea g γ =
      Geometry.leastSpanningArea (Diffeomorph.pullbackMetricCross g c.equiv.symm)
        (standardModelLoop c g γ hctr hlip) := by

  rw [Geometry.leastSpanningArea_pullbackMetricCross]
  congr 1
  exact ContinuousMap.ext fun θ ↦ (c.equiv.symm_apply_apply (γ θ)).symm

variable [connectedQ : ConnectedSpace Q]

theorem leastArea_nearby_upper_bound (g : SmoothRiemannianMetric I Q) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q),
        γ₀.Nullhomotopic → IsLipschitzLoop g γ₀ → IsLipschitzLoop g γ₁ →
        loopUniformDistance g γ₀ γ₁ < ρ →
        Geometry.leastSpanningArea g γ₁ ≤ Geometry.leastSpanningArea g γ₀ +
          C * loopUniformDistance g γ₀ γ₁ * (loopLength g γ₀ + loopLength g γ₁) := by
  obtain ⟨ρ, C, hρ, hC, hA⟩ := rfs_nearby_loop_annulus g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro γ₀ γ₁ hctr₀ hlip₀ hlip₁ hnear
  obtain ⟨A, _, _, _, harea, hattach⟩ := hA γ₀ γ₁ hlip₀ hlip₁ hnear
  exact (leastArea_le_add_of_disk_attachment g γ₀ γ₁ hctr₀ hlip₀ A
    hattach).trans (add_le_add le_rfl harea)

theorem leastArea_nearby_abs_bound (g : SmoothRiemannianMetric I Q) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q),
        γ₀.Nullhomotopic → γ₁.Nullhomotopic → IsLipschitzLoop g γ₀ → IsLipschitzLoop g γ₁ →
        loopUniformDistance g γ₀ γ₁ < ρ →
        |Geometry.leastSpanningArea g γ₀ - Geometry.leastSpanningArea g γ₁| ≤
          C * loopUniformDistance g γ₀ γ₁ * (loopLength g γ₀ + loopLength g γ₁) := by
  obtain ⟨ρ, C, hρ, hC, hbound⟩ := leastArea_nearby_upper_bound g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro γ₀ γ₁ hctr₀ hctr₁ hlip₀ hlip₁ hnear
  have h₁ := hbound γ₀ γ₁ hctr₀ hlip₀ hlip₁ hnear
  have hnear' : loopUniformDistance g γ₁ γ₀ < ρ := by
    rwa [loopUniformDistance_comm]
  have h₀ := hbound γ₁ γ₀ hctr₁ hlip₁ hlip₀ hnear'
  rw [loopUniformDistance_comm, add_comm (loopLength g γ₁)] at h₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem short_loop_disk_bridge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (g : SmoothRiemannianMetric I Q) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧
      ∀ (γ : DifferentialGeometry.Topology.freeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : Geometry.DiskCompetitor g γ, Geometry.riemannianDiskArea g u.1.map ≤ K * loopLength g γ ^ 2 := by
  classical
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q) (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  have _ : T3Space c.Q := inferInstance
  let Ψ : c.Q ≃ₘ⟮𝓘(ℝ, E), I⟯ Q := c.equiv.symm
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q := Diffeomorph.pullbackMetricCross g Ψ
  obtain ⟨σ₀, K₀, hσ₀, hK₀, hfill⟩ := Geometry.exists_short_loop_filling_bound g'
  refine ⟨(σ₀ : ℝ), (K₀ : ℝ), hσ₀, K₀.coe_nonneg, ?_⟩
  intro γ hlip hshort
  let Φc : C(Q, c.Q) := ⟨c.equiv, c.equiv.continuous⟩
  let γ' : DifferentialGeometry.Topology.freeLoop c.Q := Φc.comp γ
  have hΨγ : ∀ θ, Ψ (γ' θ) = γ θ := by
    intro θ
    simp only [γ', Φc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Ψ]
    exact c.equiv.symm_apply_apply (γ θ)
  have hLip' : ∀ x y, riemannianEDistOf g' (γ' x) (γ' y) ≤
      ((hlip.choose : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    have h := hlip.choose_spec x y
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
    rw [hΨγ x, hΨγ y]
    exact h
  have hlip' : IsLipschitzLoop g' γ' := ⟨hlip.choose, hLip'⟩
  have hγeq : (⟨Ψ, Ψ.continuous⟩ : C(c.Q, Q)).comp γ' = γ :=
    ContinuousMap.ext hΨγ
  have hlen : loopLength g' γ' = loopLength g γ := by
    rw [loopLength_pullbackMetricCross g Ψ γ', hγeq]
  have hlen' : Geometry.riemannianCurveLength g' (loopLift γ') 0 1 = loopLength g γ := by
    rw [← loopLength_eq_riemannianCurveLength g' γ' hlip', hlen]
  have hshort' : Geometry.riemannianCurveLength g' (loopLift γ') 0 1 < (σ₀ : ℝ) := by
    rw [hlen']; exact hshort
  obtain ⟨u, hu, huarea⟩ := hfill γ' hlip.choose hLip' hshort'
  rw [Geometry.mem_spanningDiskCompetitors_iff] at hu
  obtain ⟨htr, L, hL⟩ := hu
  refine ⟨⟨⟨⟨fun z => Ψ (u z), Ψ.continuous.comp u.continuous⟩, L, ?_⟩, ?_⟩, ?_⟩
  · intro z w
    have h := hL z w
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross] at h
    exact h
  · intro θ
    simp only [ContinuousMap.coe_mk]
    rw [htr θ]
    exact hΨγ θ
  · simp only [ContinuousMap.coe_mk]
    calc Geometry.riemannianDiskArea g (fun z => Ψ (u z))
        = Geometry.riemannianDiskArea g' u := (Geometry.riemannianDiskArea_pullbackMetricCross g Ψ u).symm
      _ ≤ (K₀ : ℝ) * Geometry.riemannianCurveLength g' (loopLift γ') 0 1 ^ 2 := huarea
      _ = (K₀ : ℝ) * loopLength g γ ^ 2 := by rw [hlen']

def IsWeaklyMonotoneCircleMap (ψ : C(Surgery.Topology.Circle, Surgery.Topology.Circle)) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧
    (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ t : ℝ, ψ (t : Surgery.Topology.Circle) = (φ t : Surgery.Topology.Circle)

theorem isWeaklyMonotoneCircleMap_id :
    IsWeaklyMonotoneCircleMap (ContinuousMap.id Surgery.Topology.Circle) :=
  ⟨id, continuous_id, monotone_id, fun _ => rfl, fun _ => rfl⟩

abbrev WeakDiskCompetitor (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.freeLoop Q) :=
  {u : Geometry.LipschitzDisk g // ∃ ψ : C(Surgery.Topology.Circle, Surgery.Topology.Circle),
    IsWeaklyMonotoneCircleMap ψ ∧ ∀ θ, u.map (diskBoundary θ) = γ (ψ θ)}

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem rfs_weak_boundary_trace (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (ψ : C(Surgery.Topology.Circle, Surgery.Topology.Circle))
    (hψ : IsWeaklyMonotoneCircleMap ψ)
    (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ)
    (hctr' : ContinuousMap.Nullhomotopic (γ.comp ψ)) (hlip' : IsLipschitzLoop g (γ.comp ψ)) :
    Geometry.leastSpanningArea g (γ.comp ψ) = Geometry.leastSpanningArea g γ := by
  classical
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  have _ : T3Space c.Q := inferInstance
  obtain ⟨φ, hc, hm, hp, hlift⟩ := hψ
  rw [leastArea_eq_leastSpanningArea_standardModelCopy c g (γ.comp ψ) hctr' hlip',
    leastArea_eq_leastSpanningArea_standardModelCopy c g γ hctr hlip]
  exact Geometry.leastSpanningArea_comp_weak_boundary
    (Diffeomorph.pullbackMetricCross g c.equiv.symm)
    (standardModelLoop c g γ hctr hlip)
    (standardModelLoop c g (γ.comp ψ) hctr' hlip') ψ hc hm hp hlift rfl

theorem leastArea_eq_weak_boundary_infimum (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ) :
    Geometry.leastSpanningArea g γ =
      sInf (Set.range (fun u : WeakDiskCompetitor g γ => Geometry.riemannianDiskArea g u.1.map)) := by
  let S := Set.range (fun u : WeakDiskCompetitor g γ => Geometry.riemannianDiskArea g u.1.map)
  have hS : S.Nonempty := by
    obtain ⟨u⟩ := rfs_disk_competitor_exists g γ hctr hlip
    exact ⟨Geometry.riemannianDiskArea g u.1.map,
      ⟨u.1, ContinuousMap.id _, isWeaklyMonotoneCircleMap_id, u.2⟩, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact Geometry.riemannianDiskArea_nonneg _ _
  apply le_antisymm
  · apply le_csInf hS
    rintro _ ⟨u, rfl⟩
    obtain ⟨ψ, hψ, hu⟩ := u.2
    have hctr' : ContinuousMap.Nullhomotopic (γ.comp ψ) := by
      obtain ⟨q, hq⟩ := hctr
      exact ⟨q, hq.comp (ContinuousMap.Homotopic.refl ψ)⟩
    have hlip' := isLipschitzLoop_diskTrace g u.1 (γ.comp ψ) hu
    rw [← rfs_weak_boundary_trace g γ ψ hψ hctr hlip hctr' hlip']
    exact Geometry.DiskCompetitor.leastSpanningArea_le (g := g) (γ := γ.comp ψ) ⟨u.1, hu⟩
  · apply le_csInf (competitorAreas_nonempty g γ hctr hlip)
    intro a ha
    obtain ⟨u, rfl⟩ := (Geometry.mem_spanningDiskAreas_iff g γ).mp ha
    exact csInf_le hb ⟨⟨u.1, ContinuousMap.id _, isWeaklyMonotoneCircleMap_id, u.2⟩, rfl⟩

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem leastArea_circle_homeomorph (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (ψ : Surgery.Topology.Circle ≃ₜ Surgery.Topology.Circle)
    (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ)
    (hctr' : ContinuousMap.Nullhomotopic (γ.comp ⟨ψ, ψ.continuous⟩))
    (hlip' : IsLipschitzLoop g (γ.comp ⟨ψ, ψ.continuous⟩)) :
    Geometry.leastSpanningArea g (γ.comp ⟨ψ, ψ.continuous⟩) = Geometry.leastSpanningArea g γ := by
  classical
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  have _ : T3Space c.Q := inferInstance
  rw [leastArea_eq_leastSpanningArea_standardModelCopy c g (γ.comp ⟨ψ, ψ.continuous⟩)
      hctr' hlip',
    leastArea_eq_leastSpanningArea_standardModelCopy c g γ hctr hlip]
  exact Geometry.leastSpanningArea_comp_homeomorphism
    (Diffeomorph.pullbackMetricCross g c.equiv.symm)
    (standardModelLoop c g γ hctr hlip)
    (standardModelLoop c g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip') ψ rfl

omit connectedQ in
theorem regularLeastArea_metric_comparison (g h : SmoothRiemannianMetric I Q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmetric : ∀ q (v : TangentSpace I q),
      a ^ 2 * g.inner q v v ≤ h.inner q v v ∧ h.inner q v v ≤ b ^ 2 * g.inner q v v)
    (γ : ContractibleRegularLoop (I := I) (Q := Q)) :
    a ^ 2 * regularLeastArea g γ ≤ regularLeastArea h γ ∧
      regularLeastArea h γ ≤ b ^ 2 * regularLeastArea g γ :=
  Geometry.leastSpanningArea_metric_bounds g h (sq_pos_of_pos ha)
    (sq_pos_of_pos (ha.trans_le hab)) (fun q v ↦ (hmetric q v).1)
    (fun q v ↦ (hmetric q v).2) γ.1.toContinuousLoop

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem rfs_short_loop_fillings (g : SmoothRiemannianMetric I Q) :
    ∃ σ K₀ : ℝ, 0 < σ ∧ 0 ≤ K₀ ∧
      (∀ (γ : DifferentialGeometry.Topology.freeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : Geometry.DiskCompetitor g γ, Geometry.riemannianDiskArea g u.1.map ≤ K₀ * loopLength g γ ^ 2) ∧
      (∀ (K : Type uK) [TopologicalSpace K] [CompactSpace K]
        (Γ : RegularFamily (I := I) (Q := Q) K),
        (∀ k, loopLength g (Γ k).1.toContinuousLoop < σ) →
        ∃ F : C(Icc (0 : ℝ) 1 × K, ContractibleRegularLoop (I := I) (Q := Q)),
          (∀ k, F (⟨0, by simp⟩, k) = Γ k) ∧
          ∀ k, F (⟨1, by simp⟩, k) = constantContractibleRegularLoop ((Γ k).1 0)) ∧
      ((∀ q : Q, Subsingleton (HomotopyGroup (Fin 2) Q q)) →
        ∀ (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2)),
          (∀ k, loopLength g (Γ k).1.toContinuousLoop < σ) →
          ∃ q : Q, ContinuousMap.Homotopic (contractibleRegularLoopInclusion.comp Γ)
            (ContinuousMap.const (Sphere 2)
              (⟨DifferentialGeometry.Topology.FreeLoop.constants q, ContinuousMap.nullhomotopic_of_constant q⟩ :
                DifferentialGeometry.Topology.contractibleLoop Q))) := by
  obtain ⟨σ₁, K₀, hσ₁, hK₀, hfill⟩ := short_loop_disk_bridge g
  obtain ⟨σ₂, hσ₂, hcontract⟩ :=
    exists_short_regularFamily_contracting_radius (I := I) (Q := Q) g
  obtain ⟨σ₃, hσ₃, hnull⟩ := exists_short_sphere_family_null_radius (I := I) (Q := Q) g
  refine ⟨min σ₁ (min σ₂ σ₃), K₀, lt_min hσ₁ (lt_min hσ₂ hσ₃), hK₀, ?_, ?_, ?_⟩
  · intro γ hlip hshort
    exact hfill γ hlip (lt_of_lt_of_le hshort (min_le_left _ _))
  · intro K _ _ Γ hshort
    exact hcontract Γ fun k =>
      lt_of_lt_of_le (hshort k) (le_trans (min_le_right _ _) (min_le_left _ _))
  · intro hpi Γ hshort
    exact hnull hpi Γ fun k =>
      lt_of_lt_of_le (hshort k) (le_trans (min_le_right _ _) (min_le_right _ _))

theorem short_loop_disk (g : SmoothRiemannianMetric I Q) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (γ : DifferentialGeometry.Topology.freeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : Geometry.DiskCompetitor g γ, Geometry.riemannianDiskArea g u.1.map ≤ K * loopLength g γ ^ 2 := by
  obtain ⟨σ, K, hσ, hK, hfill⟩ := short_loop_disk_bridge g
  exact ⟨σ, hσ, K, hK, hfill⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
