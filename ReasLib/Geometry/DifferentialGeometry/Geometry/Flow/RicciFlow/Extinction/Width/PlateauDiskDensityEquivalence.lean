/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonDensity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.AreaTransport
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.LeastArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.MinimalSurface.Plateau.MinimalDiskAreaDensityFrontier
import ReasLib.Geometry.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import ReasLib.Geometry.DifferentialGeometry.Topology.LoopSpace.Continuous

noncomputable section

open DifferentialGeometry.Topology (closedDisk)

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem smoothDiskAreaDensity_of_plateauDiskDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (h : PlateauDiskDensity (I := 𝓘(ℝ, E)) (Q := Q) g γ) :
    Geometry.SmoothDiskAreaDensity (E := E) g γ := by
  intro v hv
  obtain ⟨w, hwtr, htend⟩ := h (Geometry.diskCompetitorOfMem hv)
  have hdata (j : ℕ) : ∃ U : ℂ → Q, Geometry.SmoothDiskExtension (E := E) (w j).map U :=
    (Geometry.diskSmoothUpToBoundary_iff_exists_smoothDiskExtension (w j).map).mp
      (SmoothDisk.diskSmoothUpToBoundary (w j))
  choose U hU using hdata
  exact Geometry.diskAreaDensityAt_of_tendsto g (fun j => hU j)
    (fun j => (Geometry.diskTrace_eq_iff (w j).map γ).mpr (hwtr j)) htend

omit [FiniteDimensional ℝ E] in
theorem plateauDiskDensity_of_smoothDiskAreaDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : DifferentialGeometry.Topology.freeLoop Q) (h : Geometry.SmoothDiskAreaDensity (E := E) g γ) :
    PlateauDiskDensity (I := 𝓘(ℝ, E)) (Q := Q) g γ := by
  intro v
  obtain ⟨vj, Uj, hdata, htend⟩ :=
    Geometry.exists_smooth_spanning_disks_smooth_extension_tendsto_area_of_density g h v.mem
  refine ⟨fun j => smoothDiskOfSmoothDiskExtension (hdata j).1, ?_, ?_⟩
  · intro j θ
    have hmap : ⇑(smoothDiskOfSmoothDiskExtension (hdata j).1).map = vj j := rfl
    rw [hmap]
    exact (Geometry.diskTrace_eq_iff (vj j) γ).mp (hdata j).2 θ
  · exact htend

theorem smoothDiskAreaDensity_of_subsingleton [Subsingleton Q] [Nonempty Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : DifferentialGeometry.Topology.freeLoop Q) :
    Geometry.SmoothDiskAreaDensity (E := E) g γ :=
  smoothDiskAreaDensity_of_plateauDiskDensity g γ (plateauDiskDensity_of_subsingleton g γ)

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
