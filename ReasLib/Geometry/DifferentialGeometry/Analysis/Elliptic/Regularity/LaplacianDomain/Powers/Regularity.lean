/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.CutoffEstimate
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.Forcing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.LocalRegularity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Basic

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M]

open H1ComplToLpChartBridge ChartPushedWeakPartialOnVolume

omit [NeZero (Module.finrank ℝ E)] in
theorem memWkpChart_zero_of_lp (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemWkpChart (I := I) 0 2 (u : M → ℝ) := by
  intro α
  rw [MemWkp_zero]
  have hc := chartCutoffSupport_isCompact (I := I) α
  have hs := chartCutoffSupport_subset_target (I := I) α
  have hw := chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp g α
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
  have hk := memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure
    hw hc hc.measurableSet hs
  refine MemLp.of_restrict_of_ae_zero_off (s := chartCutoffSupport (I := I) α) ?_
    hc.measurableSet.nullMeasurableSet ?_
  · rwa [Measure.restrict_restrict hc.measurableSet, inter_eq_left.mpr hs]
  · exact (ae_restrict_mem (chartTargetEuclid_measurableSet α)).mono fun _ hx =>
      chartPushed_eq_zero_off_chartCutoffSupport α _ hx

variable [SigmaCompactSpace M]

/-- Elliptic regularity for the resolvent on the full Laplacian domain.
The induction supplies the one lower derivative needed by the cutoff error. -/
theorem laplacianDomain_memWkpChart_add_two (g : SmoothRiemannianMetric I M)
    {u : H1Compl g} (hu : u ∈ laplacianDomain g) {m : ℕ}
    (hf : MemWkpChart (I := I) m 2 (laplacianDomain.preimage g ⟨u, hu⟩ : M → ℝ)) :
    MemWkpChart (I := I) (m + 2) 2 (H1ComplToLp g u : M → ℝ) := by
  induction m with
  | zero => exact laplacianDomain_memWkpChart_two g hu
  | succ m ih =>
    have h₁ := ih (hf.le_of_le (Nat.le_succ m))
    intro α
    exact (MemWkp_congr_ae (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
      (laplacianDomain_chart_ae g hu α)).mp
      ((chartBilinearH1ComplDataOfLaplacianDomain g α hu).gain_two
        (laplacianDomain_chart_ae_zero g hu α)
        (laplacianDomain_source_memWkp g α hu h₁ hf))


/-- Each resolvent gains two derivatives, starting at any Sobolev order. -/
theorem memWkpChart_resolventL2_pow (g : SmoothRiemannianMetric I M) (k : ℕ)
    {f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)} {m : ℕ}
    (hf : MemWkpChart (I := I) m 2 (f : M → ℝ)) :
    MemWkpChart (I := I) (m + 2 * k) 2 ((resolventL2 g ^ k) f : M → ℝ) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, resolventL2_apply, Nat.mul_succ, ← Nat.add_assoc]
    refine laplacianDomain_memWkpChart_add_two g
      ((laplacianDomain_mem_iff g).mpr ⟨_, rfl⟩) ?_
    have he : laplacianDomain.preimage g
        ⟨resolvent g ((resolventL2 g ^ k) f), (laplacianDomain_mem_iff g).mpr ⟨_, rfl⟩⟩ =
        (resolventL2 g ^ k) f := by
      apply resolvent_injective g
      exact resolvent_laplacianDomain_preimage_eq g _
    rwa [he]

/-- The domain of the kth power embeds in chart Sobolev order 2k. -/
theorem memWkpChart_two_k_of_laplacianDomainPow
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {u : H1Compl g} (hu : u ∈ laplacianDomainPow g k) :
    MemWkpChart (I := I) (2 * k) 2 (H1ComplToLp g u : M → ℝ) := by
  cases k with
  | zero => exact memWkpChart_zero_of_lp g _
  | succ k =>
    obtain ⟨f, hf⟩ := (exists_laplacianDomainPow_lift_iff g k _).mp ⟨u, hu, rfl⟩
    rw [← hf]
    simpa only [Nat.zero_add] using
      memWkpChart_resolventL2_pow g (k + 1) (memWkpChart_zero_of_lp g f)

end Laplacian
end Analysis
end DifferentialGeometry

end
