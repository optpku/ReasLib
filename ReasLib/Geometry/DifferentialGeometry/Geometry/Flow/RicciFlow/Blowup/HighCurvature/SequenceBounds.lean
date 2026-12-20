/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Blowup.PastMaximum.SlabCompactness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointSelection.Countersequence
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.TimeDerivatives.TerminalMixedDerivatives
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomialBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomials

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]

theorem high_curvature_interval_eventually_contains_closed_window
    {T theta : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) (A : ℝ) :
    ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (highCurvatureInterval hT S x t htpos hpos i).carrier ∧
      Ioo (-A) 0 ⊆ (highCurvatureInterval hT S x t htpos hpos i).regular := by
  filter_upwards [hscalar.eventually_ge_atTop (A / theta), htlower] with i hi hti
  have hA : A ≤ S.scalar (t i) (x i) * theta := (div_le_iff₀ htheta).mp hi
  have hdeep : A ≤ t i * S.scalar (t i) (x i) := by
    simpa only [mul_comm] using hA.trans (mul_le_mul_of_nonneg_left hti (hpos i).le)
  constructor
  · intro s hs
    exact ⟨(neg_le_neg hdeep).trans hs.1, hs.2⟩
  · intro s hs
    exact ⟨(neg_le_neg hdeep).trans_lt hs.1, hs.2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M]

theorem highCurvatureFlowSequence_curvDerivNorm_eventually_le_on_closed_window
    {T theta : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) (A : ℝ) :
    ∀ᶠ i in atTop, ∀ m : ℕ, ∀ s ∈ Icc (-A) 0,
      ∀ y : ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).M,
        curvDerivNorm (I := I3) m
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S.base.metric s) y ≤
          shiLocalUniformBound 3 m 16 4 * 16 := by
  have hbound := highCurvatureFlowSequence_rmNormSq_eventually_le_of_past_scalar_maximum
    hT S hS x t htmem htpos hpos hmax hscalar
  have hwindow := high_curvature_interval_eventually_contains_closed_window
    hT S x t htpos hpos htheta htlower hscalar (A + 2)
  filter_upwards [hbound, hwindow] with i hi hwi m s hs y
  let F := (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i
  let : CompactSpace F.M := ‹CompactSpace M›
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hcarrier : Icc (s - 1) s ⊆ (highCurvatureInterval hT S x t htpos hpos i).carrier := by
    intro r hr
    exact hwi.1 ⟨by linarith [hs.1, hr.1], hr.2.trans hs.2⟩
  have hregular : Ico (s - 1) s ⊆ (highCurvatureInterval hT S x t htpos hpos i).regular := by
    intro r hr
    exact hwi.2 ⟨by linarith [hs.1, hr.1], hr.2.trans_le hs.2⟩
  have hball : IsCompact {z : F.M |
      riemannianEDistOf (I := I3) (F.S.base.metric (s - 1)) y z ≤
        ENNReal.ofReal (4 / Real.sqrt 16)} := by
    exact RiemannianMetricComplete.closedEBall_isCompact
      (RiemannianMetricComplete.of_compact (F.S.base.metric (s - 1))) y _
  have hcurv : ∀ r ∈ Icc (s - 1) s, ∀ z : F.M,
      riemannianEDistOf (I := I3) (F.S.base.metric (s - 1)) y z ≤
        ENNReal.ofReal (4 / Real.sqrt 16) →
      curvDerivNormSq (I := I3) 0 (F.S.base.metric r) z ≤ (16 : ℝ) ^ 2 := by
    intro r hr z _
    change F.rmNormSq r z ≤ (16 : ℝ) ^ 2
    exact (hi r (hcarrier hr) z).trans (by norm_num)
  have hcenter : riemannianEDistOf (I := I3) (F.S.base.metric (s - 1)) y y ≤
      ENNReal.ofReal (4 / (2 * Real.sqrt 16)) := by
    rw [riemannianEDistOf_self]
    exact zero_le
  have hb := shi_local_curvDerivNorm_terminal_of_solution_jets F.S F.isSolution
    (by omega : 2 ≤ Module.finrank ℝ ThreeSpace)
    (a := s - 1) (b := s) (K := 16) (R := 4)
    (by linarith) (by norm_num) (by norm_num) hcarrier hregular y hball hcurv
    m s ⟨by linarith, le_rfl⟩ y hcenter
  have hspan : s - (s - 1) = 1 := by ring
  simpa only [hdim, hspan, mul_one, Real.sqrt_one, one_pow, div_one] using hb

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open KappaSolutions
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_highCurvatureFlowSequence_mixedCurvatureNorm_bound_on_closed_window (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M]
        {T theta : ℝ} (hT : 0 < T)
        (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
        (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
        (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
        (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
        (∀ i s, s ∈ Icc 0 (t i) → ∀ y : M, S.scalar s y ≤ S.scalar (t i) (x i)) →
        0 < theta → (∀ᶠ i in atTop, theta ≤ t i) →
        Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop → ∀ A : ℝ,
        ∀ᶠ i in atTop, ∀ s ∈ Icc (-A) 0,
          ∀ y : ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).M,
            DifferentiableWithinAt ℝ (fun r => mixedCurvatureTensor
              ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S p q r y)
              (highCurvatureInterval hT S x t htpos hpos i).carrier s ∧
            mixedCurvatureNorm
              ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S p q s y ≤ C := by
  classical
  let B : ℕ → ℝ := fun j => shiLocalUniformBound 3 j 16 4 * 16
  refine ⟨1 + curvatureJetPolynomialNormBound (mixedJetPolynomial 3 p q) B, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  intro M _ _ _ _ _ T theta hT S hS x t htmem htpos hpos hmax htheta htlower hscalar A
  have hspatial := highCurvatureFlowSequence_curvDerivNorm_eventually_le_on_closed_window
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar A
  have hwindow := high_curvature_interval_eventually_contains_closed_window
    hT S x t htpos hpos htheta htlower hscalar (A + 2)
  filter_upwards [hspatial, hwindow] with i hi hwi s hs y
  let F := (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i
  have hsreg : s ∈ (highCurvatureInterval hT S x t htpos hpos i).regularWithTerminal := by
    rcases hs.2.lt_or_eq with hneg | rfl
    · exact Or.inl (hwi.2 ⟨by linarith [hs.1], hneg⟩)
    · exact Or.inr ⟨⟨hwi.1 ⟨by linarith [hs.1], le_rfl⟩, fun _ hr => hr.2⟩,
        Filter.mem_of_superset (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))
          (fun _ hr => hwi.2 ⟨by linarith [hs.1, hr.1], hr.2⟩)⟩
  obtain ⟨hd, hb⟩ := mixedCurvatureNorm_le_of_curvDerivNorm F.S F.isSolution
    (show Module.finrank ℝ ThreeSpace = 3 from finrank_euclideanSpace_fin)
    hsreg p q y B (fun j _ => hi j s hs y)
  exact ⟨hd, hb.trans (le_add_of_nonneg_left zero_le_one)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open KappaSolutions
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_highCurvatureFlowSequence_mixedCurvatureNorm_bound_through_order_on_closed_window
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M]
        {T theta : ℝ} (hT : 0 < T)
        (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
        (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
        (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
        (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
        (∀ i s, s ∈ Icc 0 (t i) → ∀ y : M, S.scalar s y ≤ S.scalar (t i) (x i)) →
        0 < theta → (∀ᶠ i in atTop, theta ≤ t i) →
        Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop → ∀ A : ℝ,
        ∀ᶠ i in atTop, ∀ p q : ℕ, p + 2 * q ≤ N → ∀ s ∈ Icc (-A) 0,
          ∀ y : ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).M,
            DifferentiableWithinAt ℝ (fun r => mixedCurvatureTensor
              ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S p q r y)
              (highCurvatureInterval hT S x t htpos hpos i).carrier s ∧
            mixedCurvatureNorm
              ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S p q s y ≤ C := by
  classical
  choose C hC hbound using fun p q : ℕ =>
    exists_highCurvatureFlowSequence_mixedCurvatureNorm_bound_on_closed_window.{u} p q
  let K : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), C j k
  have hsum : 0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), C j k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (hC j k).le
  have hCK (p q : ℕ) (hp : p ≤ N) (hq : q ≤ N) : C p q ≤ K := by
    have hqmem : q ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hpmem : p ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hqsum : C p q ≤ ∑ k ∈ Finset.range (N + 1), C p k :=
      Finset.single_le_sum (fun k _ => (hC p k).le) hqmem
    have hpsum : (∑ k ∈ Finset.range (N + 1), C p k) ≤
        ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), C j k :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => (hC j k).le) hpmem
    exact (hqsum.trans hpsum).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨K, add_pos_of_pos_of_nonneg zero_lt_one hsum, ?_⟩
  intro M _ _ _ _ _ T theta hT S hS x t htmem htpos hpos hmax htheta htlower hscalar A
  have hall := Filter.eventually_all.2 (fun p : Fin (N + 1) =>
    Filter.eventually_all.2 (fun q : Fin (N + 1) =>
      hbound p.val q.val hT S hS x t htmem htpos hpos hmax htheta htlower hscalar A))
  filter_upwards [hall] with i hi p q hpq s hs y
  have hp : p ≤ N := by omega
  have hq : q ≤ N := by omega
  have hv := hi ⟨p, by omega⟩ ⟨q, by omega⟩ s hs y
  exact ⟨hv.1, hv.2.trans (hCK p q hp hq)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem highCurvatureFlowSequence_metricNoncollapsed
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
    {T kappa radius : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hbelow : SpatiallyKappaNoncollapsedBelowScale S kappa radius)
    (i : ℕ) (s : ℝ) (hs : s ∈ (highCurvatureInterval hT S x t htpos hpos i).carrier) :
    MetricNoncollapsed
      (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime s).obj i)
      kappa (Ioc 0 (Real.sqrt (S.scalar (t i) (x i)) * radius)) := by
  apply metricNoncollapsed_atTime_of_spatiallyKappaNoncollapsedBelowScale
    ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i) _ hs
  exact spatiallyKappaNoncollapsed_timeRestrict
    (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i)
    (parabolic_spatial_noncollapse S (t i) (S.scalar (t i) (x i)) (hpos i) (htmem i)
      kappa radius hbelow)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
