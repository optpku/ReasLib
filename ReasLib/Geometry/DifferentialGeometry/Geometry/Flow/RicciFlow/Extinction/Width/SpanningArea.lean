/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.CalculusBackground
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Loops
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaPullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.RegionCongruence
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.CylinderArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.AnnulusCompetitor

noncomputable section

open DifferentialGeometry.Geometry (LipschitzDisk DiskCompetitor)
open DifferentialGeometry.Topology (closedDisk diskBoundary)

open Bundle Manifold Set MeasureTheory Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

def diskCenter : closedDisk := ⟨0, by simp⟩

private theorem norm_toCircle_sub_one_le (x : Surgery.Topology.Circle) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ (2 * Real.pi) * ‖x‖ := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [mul_comm (2 * Real.pi), ← div_le_iff₀ hp]
  apply QuotientAddGroup.le_norm_iff.mpr
  intro t ht
  rw [← ht, AddCircle.toCircle_apply_mk]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  apply (div_le_iff₀ hp).mpr
  have he : Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [he] at hb
  have hn : ‖2 * Real.pi * t‖ = ‖t‖ * (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, Real.norm_eq_abs]
    ring
  simpa only [div_one, Circle.coe_exp] using hb.trans_eq hn

private theorem diskBoundary_lipschitz :
    LipschitzWith ⟨2 * Real.pi, by positivity⟩ diskBoundary := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have halg : (AddCircle.toCircle x : ℂ) - (AddCircle.toCircle y : ℂ) =
      ((AddCircle.toCircle (x - y) : ℂ) - 1) * (AddCircle.toCircle y : ℂ) := by
    have hadd : AddCircle.toCircle (x - y) * AddCircle.toCircle y = AddCircle.toCircle x := by
      rw [← AddCircle.toCircle_add, sub_add_cancel]
    have hc := congrArg (fun z : _root_.Circle => (z : ℂ)) hadd
    change (AddCircle.toCircle (x - y) : ℂ) * (AddCircle.toCircle y : ℂ) = _ at hc
    rw [sub_mul, hc, one_mul]
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(AddCircle.toCircle x : ℂ) - (AddCircle.toCircle y : ℂ)‖ ≤
    (2 * Real.pi) * dist x y
  rw [halg, norm_mul, (AddCircle.toCircle y).norm_coe, mul_one, dist_eq_norm]
  exact norm_toCircle_sub_one_le (x - y)

abbrev Annulus := Icc (0 : ℝ) 1 × Surgery.Topology.Circle

private def annulusProjection (p : ℝ × Surgery.Topology.Circle) : Annulus :=
  (projIcc 0 1 zero_le_one p.1, p.2)

private theorem annulusProjection_lipschitz : LipschitzWith 1 annulusProjection := by
  have h := ((LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).comp
    (LipschitzWith.prod_fst (α := ℝ) (β := Surgery.Topology.Circle))).prodMk
      (LipschitzWith.prod_snd (α := ℝ) (β := Surgery.Topology.Circle))
  simpa only [annulusProjection, one_mul, max_self, Function.comp_apply] using! h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- Clamp the radial parameter before passing to the periodic lift. -/
def annulusExtension (u : Annulus → Q) : ℂ → Q :=
  Geometry.cylinderLift (u ∘ annulusProjection)

omit [TopologicalSpace Q] in
theorem annulusExtension_agrees (u : Annulus → Q) {z : ℂ}
    (hz : z ∈ Analysis.unitSquare) :
    annulusExtension u z = u (⟨z.re, hz.1⟩, (z.im : Surgery.Topology.Circle)) := by
  simp only [annulusExtension, Geometry.cylinderLift, Function.comp_apply, annulusProjection,
    projIcc_of_mem zero_le_one hz.1]

def annulusArea (g : SmoothRiemannianMetric I Q) (u : Annulus → Q) : ℝ :=
  Geometry.riemannianArea g (annulusExtension u) Analysis.unitSquare

structure LipschitzAnnulus (g : SmoothRiemannianMetric I Q) where
  map : C(Annulus, Q)
  isLipschitz : ∃ L : ℝ≥0, ∀ z w : Annulus,
    riemannianEDistOf g (map z) (map w) ≤ (L : ℝ≥0∞) * edist z w

theorem annulusArea_nonneg (g : SmoothRiemannianMetric I Q) (u : Annulus → Q) :
    0 ≤ annulusArea g u := Geometry.riemannianArea_nonneg _ _ _

def constantLipschitzDisk (g : SmoothRiemannianMetric I Q) (q : Q) : LipschitzDisk g :=
  ⟨ContinuousMap.const closedDisk q, 0, fun _ _ => by
    change riemannianEDistOf g q q ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le⟩

def constantDiskCompetitor (g : SmoothRiemannianMetric I Q) (q : Q) :
    DiskCompetitor g (DifferentialGeometry.Topology.FreeLoop.constants q) :=
  ⟨constantLipschitzDisk g q, fun _ => rfl⟩

theorem disk_uniqueDiffWithinAt (z : closedDisk) :
    UniqueDiffWithinAt ℝ (Metric.closedBall (0 : ℂ) 1) (z : ℂ) := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) _ z z.property
  exact (Metric.nonempty_ball.mpr (show (0 : ℝ) < 1 by norm_num) :
    (Metric.ball (0 : ℂ) 1).Nonempty).mono Metric.ball_subset_interior_closedBall

theorem LipschitzAnnulus.integrable_jacobian [FiniteDimensional ℝ E] [I.Boundaryless] [T3Space Q]
    {g : SmoothRiemannianMetric I Q} (u : LipschitzAnnulus g) :
    IntegrableOn (Geometry.riemannianAreaDensity g (annulusExtension u.map)) Analysis.unitSquare := by
  obtain ⟨K, hK⟩ := u.isLipschitz
  have hu (p q : ℝ × Surgery.Topology.Circle) :
      riemannianEDistOf g ((u.map ∘ annulusProjection) p) ((u.map ∘ annulusProjection) q) ≤
        (K : ℝ≥0∞) * edist p q :=
    (hK _ _).trans (mul_le_mul_right (by simpa using annulusProjection_lipschitz p q) _)
  obtain ⟨L, hL⟩ := Geometry.cylinderLift_riemannian_lipschitz g hu
  let : IsFiniteMeasure (volume.restrict Analysis.unitSquare) :=
    isFiniteMeasure_restrict.mpr Analysis.isCompact_unitSquare.measure_lt_top.ne
  exact Geometry.integrableOn_riemannianAreaDensity_of_lipschitz g hL _

variable [finiteDimensionalE : FiniteDimensional ℝ E] [boundarylessI : I.Boundaryless]
  [t2Q : T2Space Q] [compactQ : CompactSpace Q] [connectedQ : ConnectedSpace Q]

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ

omit boundarylessI connectedQ in
theorem isLipschitzLoop_metric_iff (g h : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) : IsLipschitzLoop g γ ↔ IsLipschitzLoop h γ := by
  have htransfer (g h : SmoothRiemannianMetric I Q)
      (hlip : IsLipschitzLoop g γ) : IsLipschitzLoop h γ := by
    obtain ⟨c, hc, hbound⟩ := metric_lower_bound_of_compact g h
    obtain ⟨L, hL⟩ := hlip
    have hb := Geometry.metric_upper_lipschitz g h (inv_pos.mpr hc)
      (Geometry.metric_lower_inverse_upper h g hc hbound)
    exact ⟨_, Geometry.riemannian_lipschitz_comp g h (f := id) hL hb⟩
  exact ⟨htransfer g h, htransfer h g⟩

def loopUniformDistance (g : SmoothRiemannianMetric I Q)
    (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q) : ℝ :=
  sSup (Set.range (fun θ => (riemannianEDistOf g (γ₀ θ) (γ₁ θ)).toReal))

omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem loopUniformDistance_comm (g : SmoothRiemannianMetric I Q)
    (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q) :
    loopUniformDistance g γ₀ γ₁ = loopUniformDistance g γ₁ γ₀ := by
  have hd (x y : Q) : riemannianEDistOf g x y = riemannianEDistOf g y x := by
    let : Bundle.RiemannianBundle (TangentSpace I : Q → Type _) := ⟨g.toRiemannianMetric⟩
    change Manifold.riemannianEDist I x y = Manifold.riemannianEDist I y x
    exact Manifold.riemannianEDist_comm (I := I) (x := x) (y := y)
  exact congrArg sSup (congrArg Set.range (funext fun θ => congrArg ENNReal.toReal (hd _ _)))

omit connectedQ in
theorem disk_annulus_gluing (g : SmoothRiemannianMetric I Q)
    (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q) (u : DiskCompetitor g γ₀) (A : LipschitzAnnulus g)
    (htrace₀ : ∀ θ, A.map (⟨0, by simp⟩, θ) = γ₀ θ)
    (htrace₁ : ∀ θ, A.map (⟨1, by simp⟩, θ) = γ₁ θ) :
    ∃ v : DiskCompetitor g γ₁,
      Geometry.riemannianDiskArea g v.1.map = Geometry.riemannianDiskArea g u.1.map + annulusArea g A.map := by
  classical
  obtain ⟨Lu, hLu⟩ := u.1.isLipschitz
  obtain ⟨La, hLa⟩ := A.isLipschitz
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : TopologicalSpace c.Q := c.topos
  let _ : ChartedSpace E c.Q := c.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ c.Q := c.mfld
  let _ : T2Space c.Q := c.t2
  have _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have _ : T3Space c.Q := inferInstance
  let Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    Diffeomorph.pullbackMetricCross g Φ.symm
  let proj := annulusProjection
  let U : ℂ → c.Q := fun z => Φ (Geometry.diskExtension u.1.map z)
  let H' : ℝ × Surgery.Topology.Circle → c.Q := fun p => Φ (A.map (proj p))
  have hproj : LipschitzWith 1 proj := annulusProjection_lipschitz
  have hproj_edist (p q : ℝ × Surgery.Topology.Circle) :
      edist (proj p) (proj q) ≤ edist p q := by
    exact (hproj p q).trans_eq (one_mul _)
  have hH' : ∀ p q : ℝ × Surgery.Topology.Circle,
      riemannianEDistOf g' (H' p) (H' q) ≤ (La : ℝ≥0∞) * edist p q := by
    intro p q
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g Φ.symm (H' p) (H' q)]
    simp only [H', Φ.symm_apply_apply]
    calc riemannianEDistOf g (A.map (proj p)) (A.map (proj q))
        ≤ (La : ℝ≥0∞) * edist (proj p) (proj q) := hLa (proj p) (proj q)
      _ ≤ (La : ℝ≥0∞) * edist p q := mul_le_mul' le_rfl (hproj_edist p q)
  have hU' : ∀ z w : ℂ, riemannianEDistOf g' (U z) (U w) ≤ (Lu : ℝ≥0∞) * edist z w := by
    intro z w
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g Φ.symm (U z) (U w)]
    simp only [U, Φ.symm_apply_apply, Geometry.diskExtension, Function.comp_apply]
    calc riemannianEDistOf g (u.1.map (Geometry.diskRetraction z))
          (u.1.map (Geometry.diskRetraction w))
        ≤ (Lu : ℝ≥0∞) * edist (Geometry.diskRetraction z) (Geometry.diskRetraction w) :=
          hLu (Geometry.diskRetraction z) (Geometry.diskRetraction w)
      _ ≤ (Lu : ℝ≥0∞) * edist z w :=
          mul_le_mul' le_rfl ((Geometry.diskRetraction_lipschitz z w).trans_eq (one_mul _))
  have hglue : ∀ θ : Surgery.Topology.Circle,
      U (AddCircle.toCircle θ : ℂ) = H' (0, θ) := by
    intro θ
    let b : closedDisk := ⟨(AddCircle.toCircle θ : ℂ), by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (AddCircle.toCircle θ).norm_coe.le⟩
    have hb : b = diskBoundary θ := Subtype.ext rfl
    have hdr : Geometry.diskRetraction (AddCircle.toCircle θ : ℂ) = diskBoundary θ := by
      rw [← hb]
      exact Geometry.diskRetraction_coe b
    have hp : proj (0, θ) = ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), θ) := by
      have hp0 : projIcc 0 1 zero_le_one (0 : ℝ) = (⟨0, by simp⟩ : Icc (0 : ℝ) 1) :=
        (projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)).trans (Subtype.ext rfl)
      simp only [proj, annulusProjection, hp0]
    have hlef : U (AddCircle.toCircle θ : ℂ) = Φ (γ₀ θ) := by
      simp only [U, Geometry.diskExtension, Function.comp_apply, hdr, u.2 θ]
    have hrig : H' (0, θ) = Φ (γ₀ θ) := by
      simp only [H', hp, htrace₀ θ]
    rw [hlef, hrig]
  obtain ⟨Ka, hKa⟩ := Geometry.attachDiskAnnulus_riemannian_lipschitz g' hU' hH' hglue
  have harea := Geometry.attachDiskAnnulus_area g' hU' hH' hglue
  have hcont : Continuous (DifferentialGeometry.Topology.attachDiskAnnulus U H') :=
    Geometry.continuous_of_riemannian_lipschitz g' hKa
  let vmap : C(closedDisk, Q) :=
    ⟨fun z => Φ.symm (DifferentialGeometry.Topology.attachDiskAnnulus U H' (z : ℂ)),
      (Φ.symm.continuous.comp hcont).comp continuous_subtype_val⟩
  have hvlip : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (vmap z) (vmap w) ≤ (L : ℝ≥0∞) * edist z w := by
    refine ⟨Ka, fun z w => ?_⟩
    simp only [vmap, ContinuousMap.coe_mk]
    rw [← DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g Φ.symm
      (DifferentialGeometry.Topology.attachDiskAnnulus U H' (z : ℂ))
      (DifferentialGeometry.Topology.attachDiskAnnulus U H' (w : ℂ))]
    exact hKa (z : ℂ) (w : ℂ)
  have hvtrace : ∀ θ : Surgery.Topology.Circle, vmap (diskBoundary θ) = γ₁ θ := by
    intro θ
    have hb : DifferentialGeometry.Topology.attachDiskAnnulus U H' (diskBoundary θ : ℂ) =
        H' (1, θ) :=
      DifferentialGeometry.Topology.attachDiskAnnulus_boundary U H' θ
    have hp1 : proj (1, θ) = ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), θ) := by
      have hp : projIcc 0 1 zero_le_one (1 : ℝ) = (⟨1, by simp⟩ : Icc (0 : ℝ) 1) :=
        (projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)).trans (Subtype.ext rfl)
      simp only [proj, annulusProjection, hp]
    have h1 : H' (1, θ) = Φ (γ₁ θ) := by
      simp only [H', hp1, htrace₁ θ]
    simp only [vmap, ContinuousMap.coe_mk, hb, h1, Φ.symm_apply_apply]
  have hdisk : Geometry.riemannianDiskArea g u.1.map =
      Geometry.riemannianArea g' U (Metric.closedBall (0 : ℂ) 1) := by
    rw [Geometry.riemannianDiskArea, Geometry.riemannianArea_pullbackMetricCross]
    simp only [U, Φ.symm_apply_apply]
  have hann : Geometry.cylinderArea g' H' = annulusArea g A.map := by
    rw [Geometry.cylinderArea, Geometry.riemannianArea_pullbackMetricCross]
    simp only [Geometry.cylinderLift, H', Φ.symm_apply_apply]
    rfl
  have hglued : Geometry.riemannianDiskArea g vmap =
      Geometry.riemannianArea g' (DifferentialGeometry.Topology.attachDiskAnnulus U H')
        (Metric.closedBall (0 : ℂ) 1) := by
    rw [Geometry.riemannianArea_pullbackMetricCross]
    exact Geometry.riemannianDiskArea_eq_of_extension _ _ _ (fun _ ↦ rfl)
  refine ⟨⟨{ map := vmap, isLipschitz := hvlip }, hvtrace⟩, ?_⟩
  exact hglued.trans (harea.trans (congrArg₂ (· + ·) hdisk.symm hann))

theorem rfs_nearby_loop_annulus (g : SmoothRiemannianMetric I Q) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q),
        IsLipschitzLoop g γ₀ → IsLipschitzLoop g γ₁ →
        loopUniformDistance g γ₀ γ₁ < ρ →
        ∃ A : LipschitzAnnulus g,
          (∀ θ, A.map (⟨0, by simp⟩, θ) = γ₀ θ) ∧
          (∀ θ, A.map (⟨1, by simp⟩, θ) = γ₁ θ) ∧
          (∀ θ (s t : Icc (0 : ℝ) 1),
            riemannianEDistOf g (A.map (s, θ)) (A.map (t, θ)) =
              ENNReal.ofReal |(s : ℝ) - t| * riemannianEDistOf g (γ₀ θ) (γ₁ θ)) ∧
          annulusArea g A.map ≤ C * loopUniformDistance g γ₀ γ₁ *
            (loopLength g γ₀ + loopLength g γ₁) ∧
          ∀ u : DiskCompetitor g γ₀, ∃ v : DiskCompetitor g γ₁,
            Geometry.riemannianDiskArea g v.1.map = Geometry.riemannianDiskArea g u.1.map + annulusArea g A.map := by
  classical
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : TopologicalSpace c.Q := c.topos
  let _ : ChartedSpace E c.Q := c.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ c.Q := c.mfld
  let _ : T2Space c.Q := c.t2
  have _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have _ : T3Space c.Q := inferInstance
  have _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    Diffeomorph.pullbackMetricCross g Φ.symm
  let Φc : C(Q, c.Q) := ⟨fun x => Φ x, Φ.continuous⟩
  have hdist (x y : c.Q) :
      riemannianEDistOf g' x y = riemannianEDistOf g (Φ.symm x) (Φ.symm y) :=
    DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g Φ.symm x y
  have hdict (γ₀ γ₁ : DifferentialGeometry.Topology.freeLoop Q) :
      (Geometry.riemannianLoopDistance g' (Φc.comp γ₀) (Φc.comp γ₁) : ℝ) =
        loopUniformDistance g γ₀ γ₁ := by
    rw [loopUniformDistance, Geometry.riemannianLoopDistance_eq_iSup]
    have hbdd : BddAbove (Set.range (fun θ : Surgery.Topology.Circle =>
        (riemannianEDistOf g' (Φc.comp γ₀ θ) (Φc.comp γ₁ θ)).toReal)) := by
      refine ⟨(⨆ θ, riemannianEDistOf g' (Φc.comp γ₀ θ) (Φc.comp γ₁ θ)).toReal, ?_⟩
      rintro x ⟨θ, rfl⟩
      exact ENNReal.toReal_mono
        (Geometry.riemannianLoopEDist_ne_top g' (Φc.comp γ₀) (Φc.comp γ₁))
        (le_iSup (fun θ => riemannianEDistOf g' (Φc.comp γ₀ θ) (Φc.comp γ₁ θ)) θ)
    have hfun : (fun θ : Surgery.Topology.Circle =>
          (riemannianEDistOf g' (Φc.comp γ₀ θ) (Φc.comp γ₁ θ)).toReal) =
        (fun θ => (riemannianEDistOf g (γ₀ θ) (γ₁ θ)).toReal) := by
      funext θ
      rw [hdist]
      simp only [Φc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Φ.symm_apply_apply]
    rw [hfun] at hbdd ⊢
    exact le_antisymm (ciSup_le fun θ => le_csSup hbdd ⟨θ, rfl⟩)
      (csSup_le (Set.range_nonempty _) fun x hx => by
        rcases hx with ⟨θ, rfl⟩
        exact le_ciSup hbdd θ)
  obtain ⟨ρ', C', hρ', hC', hmain⟩ := Geometry.exists_nearby_loop_annulus g'
  refine ⟨(ρ' : ℝ), (C' : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast hρ'
  · exact_mod_cast hC'
  · intro γ₀ γ₁ hl₀ hl₁ hnear
    obtain ⟨L₀, hL₀⟩ := hl₀
    obtain ⟨L₁, hL₁⟩ := hl₁
    have hγ₀' : ∀ s t : Surgery.Topology.Circle,
        riemannianEDistOf g' (Φc.comp γ₀ s) (Φc.comp γ₀ t) ≤ (L₀ : ℝ≥0∞) * edist s t := by
      intro s t
      rw [hdist]
      simp only [Φc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Φ.symm_apply_apply]
      exact hL₀ s t
    have hγ₁' : ∀ s t : Surgery.Topology.Circle,
        riemannianEDistOf g' (Φc.comp γ₁ s) (Φc.comp γ₁ t) ≤ (L₁ : ℝ≥0∞) * edist s t := by
      intro s t
      rw [hdist]
      simp only [Φc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Φ.symm_apply_apply]
      exact hL₁ s t
    have hnear' : Geometry.riemannianLoopDistance g' (Φc.comp γ₀) (Φc.comp γ₁) < ρ' := by
      have h : (Geometry.riemannianLoopDistance g' (Φc.comp γ₀) (Φc.comp γ₁) : ℝ) < (ρ' : ℝ) := by
        rw [hdict γ₀ γ₁]
        exact hnear
      exact_mod_cast h
    obtain ⟨⟨K, hK⟩, harea, _⟩ := hmain (Φc.comp γ₀) (Φc.comp γ₁) L₀ L₁ hγ₀' hγ₁' hnear'
    have hfin (θ : Surgery.Topology.Circle) :
        riemannianEDistOf g' (Φc.comp γ₀ θ) (Φc.comp γ₁ θ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_
        (Geometry.riemannianEDist_le_loopDistance g' (Φc.comp γ₀) (Φc.comp γ₁) θ)
      rw [Geometry.riemannianLoopDistance_coe]
      exact Geometry.riemannianLoopEDist_ne_top g' (Φc.comp γ₀) (Φc.comp γ₁)
    let Φgeo : ℝ × Surgery.Topology.Circle → c.Q :=
      fun p => Geometry.geodesicAnnulus g' (Φc.comp γ₀) (Φc.comp γ₁) p
    have hΦgeo : Continuous Φgeo :=
      Geometry.continuous_of_riemannian_lipschitz g' (fun p q => hK p q)
    have hpairs : LipschitzWith 1 (fun p : Annulus => ((p.1 : ℝ), p.2)) := by
      simpa only [one_mul, max_self, Function.comp_apply] using
        ((LipschitzWith.subtype_val (Icc (0 : ℝ) 1)).comp
          (LipschitzWith.prod_fst (α := Icc (0 : ℝ) 1) (β := Surgery.Topology.Circle))).prodMk
            (LipschitzWith.prod_snd (α := Icc (0 : ℝ) 1) (β := Surgery.Topology.Circle))
    have hAlip : ∀ p q : Annulus,
        riemannianEDistOf g (Φ.symm (Φgeo ((p.1 : ℝ), p.2)))
          (Φ.symm (Φgeo ((q.1 : ℝ), q.2))) ≤ (K : ℝ≥0∞) * edist p q := by
      intro p q
      rw [← hdist (Φgeo ((p.1 : ℝ), p.2)) (Φgeo ((q.1 : ℝ), q.2))]
      calc riemannianEDistOf g' (Φgeo ((p.1 : ℝ), p.2)) (Φgeo ((q.1 : ℝ), q.2))
          ≤ (K : ℝ≥0∞) * edist ((p.1 : ℝ), p.2) ((q.1 : ℝ), q.2) := hK _ _
        _ ≤ (K : ℝ≥0∞) * edist p q := mul_le_mul' le_rfl ((hpairs p q).trans_eq (one_mul _))
    let A : LipschitzAnnulus g :=
      { map := ⟨fun p => Φ.symm (Φgeo ((p.1 : ℝ), p.2)),
          Φ.symm.continuous.comp (hΦgeo.comp hpairs.continuous)⟩
        isLipschitz := ⟨K, hAlip⟩ }
    have hA (s : Icc (0 : ℝ) 1) (θ : Surgery.Topology.Circle) :
        A.map (s, θ) = Φ.symm (Φgeo ((s : ℝ), θ)) := rfl
    have hΦc₀ (θ : Surgery.Topology.Circle) : (Φc.comp γ₀) θ = Φ (γ₀ θ) := rfl
    have hΦc₁ (θ : Surgery.Topology.Circle) : (Φc.comp γ₁) θ = Φ (γ₁ θ) := rfl
    have hΦgeop (p : ℝ × Surgery.Topology.Circle) :
        Φgeo p = Geometry.geodesicAnnulus g' (Φc.comp γ₀) (Φc.comp γ₁) p := rfl
    have h0 : ∀ θ : Surgery.Topology.Circle, A.map (⟨0, by simp⟩, θ) = γ₀ θ := by
      intro θ
      rw [hA ⟨0, by simp⟩ θ, hΦgeop, Geometry.geodesicAnnulus_zero, hΦc₀ θ,
        Φ.symm_apply_apply]
    have h1 : ∀ θ : Surgery.Topology.Circle, A.map (⟨1, by simp⟩, θ) = γ₁ θ := by
      intro θ
      rw [hA ⟨1, by simp⟩ θ, hΦgeop,
        Geometry.geodesicAnnulus_one g' (Φc.comp γ₀) (Φc.comp γ₁) θ (hfin θ),
        hΦc₁ θ, Φ.symm_apply_apply]
    have hrad : ∀ θ (s t : Icc (0 : ℝ) 1),
        riemannianEDistOf g (A.map (s, θ)) (A.map (t, θ)) =
          ENNReal.ofReal |(s : ℝ) - t| * riemannianEDistOf g (γ₀ θ) (γ₁ θ) := by
      intro θ s t
      have hp_s : projIcc 0 1 zero_le_one (s : ℝ) = s := projIcc_of_mem zero_le_one s.property
      have hp_t : projIcc 0 1 zero_le_one (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
      simp only [hA, hΦgeop, Geometry.geodesicAnnulus, hp_s, hp_t, hΦc₀ θ, hΦc₁ θ]
      rw [← hdist,
        Geometry.riemannianEDistOf_geodesicInterpolation (g := g') (x := Φ (γ₀ θ))
          (y := Φ (γ₁ θ)) (by simpa only [hΦc₀ θ, hΦc₁ θ] using hfin θ) s.property t.property,
        hdist]
      simp only [Φ.symm_apply_apply]
    have hlen (γ : DifferentialGeometry.Topology.freeLoop Q) :
        loopLength g' (Φc.comp γ) = loopLength g γ := by
      rw [loopLength_pullbackMetricCross]
      congr 1
    have hl₀len : Geometry.riemannianCurveLength g' (loopLift (Φc.comp γ₀)) 0 1 =
        loopLength g γ₀ := by
      rw [← loopLength_eq_riemannianCurveLength g' (Φc.comp γ₀) ⟨L₀, hγ₀'⟩,
        hlen γ₀]
    have hl₁len : Geometry.riemannianCurveLength g' (loopLift (Φc.comp γ₁)) 0 1 =
        loopLength g γ₁ := by
      rw [← loopLength_eq_riemannianCurveLength g' (Φc.comp γ₁) ⟨L₁, hγ₁'⟩,
        hlen γ₁]
    have hann : annulusArea g A.map = Geometry.cylinderArea g' Φgeo := by
      rw [annulusArea, Geometry.cylinderArea, Geometry.riemannianArea_pullbackMetricCross]
      apply Geometry.riemannianArea_congr_on_convex _ Analysis.convex_unitSquare
      intro z hz
      rw [annulusExtension_agrees A.map hz]
      rfl
    have hgeo : Geometry.cylinderArea g' Φgeo =
        Geometry.geodesicAnnulusArea g' (Φc.comp γ₀) (Φc.comp γ₁) := by
      rw [← Geometry.geodesicAnnulusArea_eq_cylinderArea g' (Φc.comp γ₀) (Φc.comp γ₁)]
    refine ⟨A, h0, h1, hrad, ?_, ?_⟩
    · rw [hann, hgeo]
      calc Geometry.geodesicAnnulusArea g' (Φc.comp γ₀) (Φc.comp γ₁)
          ≤ (C' : ℝ) * (Geometry.riemannianLoopDistance g' (Φc.comp γ₀) (Φc.comp γ₁) : ℝ) *
              (Geometry.riemannianCurveLength g' (loopLift (Φc.comp γ₀)) 0 1 +
                Geometry.riemannianCurveLength g' (loopLift (Φc.comp γ₁)) 0 1) := harea
        _ = (C' : ℝ) * loopUniformDistance g γ₀ γ₁ * (loopLength g γ₀ + loopLength g γ₁) := by
            rw [hdict γ₀ γ₁, hl₀len, hl₁len]
    · intro u
      exact disk_annulus_gluing g γ₀ γ₁ u A h0 h1

omit connectedQ in
theorem rfs_disk_competitor_exists (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (hctr : ContinuousMap.Nullhomotopic γ) (hlip : IsLipschitzLoop g γ) :
    Nonempty (DiskCompetitor g γ) := by
  obtain ⟨L, hL⟩ := hlip
  obtain ⟨_, hu⟩ := Geometry.spanningDiskCompetitors_nonempty_of_boundaryless g hL hctr
  exact ⟨Geometry.diskCompetitorOfMem hu⟩

omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem isLipschitzLoop_diskTrace
    (g : SmoothRiemannianMetric I Q)
    (u : LipschitzDisk g) (γ : DifferentialGeometry.Topology.freeLoop Q)
    (htrace : ∀ θ, u.map (diskBoundary θ) = γ θ) : IsLipschitzLoop g γ := by
  obtain ⟨L, hL⟩ := u.isLipschitz
  let K : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  refine ⟨L * K, fun x y => ?_⟩
  rw [← htrace x, ← htrace y]
  calc
    riemannianEDistOf g (u.map (diskBoundary x)) (u.map (diskBoundary y)) ≤
        (L : ℝ≥0∞) * edist (diskBoundary x) (diskBoundary y) := hL _ _
    _ ≤ (L : ℝ≥0∞) * ((K : ℝ≥0∞) * edist x y) :=
      mul_le_mul' le_rfl (diskBoundary_lipschitz x y)
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
