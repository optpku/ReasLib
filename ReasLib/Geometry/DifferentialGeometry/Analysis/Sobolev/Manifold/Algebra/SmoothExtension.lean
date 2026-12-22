/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.SmoothExtension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

lemma smoothExtension_three_factor
    [T2Space M] [SigmaCompactSpace M]
    (α : M) {b u v : M → ℝ}
    (hb_one : ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
      I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ), b x = 1) :
    smoothExtensionScalar (I := I) (M := M) α
        (fun x => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x * v x) =
      (fun y : EuclN =>
        smoothExtensionScalar (I := I) (M := M) α
          (fun x => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) y *
        smoothExtensionScalar (I := I) (M := M) α (fun x => b x * v x) y) := by
  rw [smoothExtension_mul_eq (I := I) (M := M) α
    (fun x => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x)
    (fun x => b x * v x)]
  congr 1
  funext x
  by_cases hρ : (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
    : C^∞⟮I, M; ℝ⟯) x = 0
  · rw [hρ]; ring
  · have hx_support : x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ (Function.mem_support.mpr hρ)
    have hb_x : b x = 1 := hb_one x hx_support
    rw [hb_x]; ring

omit [IsManifold I ∞ M] in
lemma tsupport_smoothExtension_subset_chartTarget
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    tsupport (smoothExtensionScalar (I := I) (M := M) α f) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  (tsupport_smoothExtension_subset_image (I := I) (M := M) α hf_support).trans
    (image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid (I := I) (M := M) hf_support)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
