/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMulQuant
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.HigherOrderBound
import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


lemma wkpNorm_smooth_coef_mul_ae_zero_factor_le_uniform
    (α : M) (K : ℕ)
    {coef : EuclN → ℝ}
    {Kkern : Set EuclN}
    (hKkern_compact : IsCompact Kkern)
    (hKkern_in : Kkern ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ factor : EuclN → ℝ,
        MemWkp (d := Module.finrank ℝ E) K 2 factor
            (chartTargetEuclid (I := I) (M := M) α) →
        (∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
          y ∉ Kkern → factor y = 0) →
        MemWkp (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α) ∧
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => coef y * factor y)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal C *
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
                (chartTargetEuclid (I := I) (M := M) α) := by
  obtain ⟨C, hC, h⟩ := wkpNorm_mul_le_of_eqOn_compact (d := Module.finrank ℝ E)
    K (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
    hKkern_compact hKkern_in hcoef_chart (Set.eqOn_refl coef Kkern)
  exact ⟨C, hC.le, fun factor hf hz =>
    h factor hf ((ae_restrict_sdiff_iff hKkern_compact.measurableSet).mpr hz)⟩

lemma wkpNorm_smooth_coef_mul_ae_zero_factor_le
    (α : M) (K : ℕ)
    {coef factor : EuclN → ℝ}
    {Kkern : Set EuclN}
    (hKkern_compact : IsCompact Kkern)
    (hKkern_in : Kkern ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α))
    (hfactor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 factor
      (chartTargetEuclid (I := I) (M := M) α))
    (hfactor_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ Kkern → factor y = 0) :
    MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => coef y * factor y)
        (chartTargetEuclid (I := I) (M := M) α) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) := by
  obtain ⟨C, hC, h⟩ := wkpNorm_smooth_coef_mul_ae_zero_factor_le_uniform (I := I) α K
    hKkern_compact hKkern_in hcoef_chart
  obtain ⟨hm, hb⟩ := h factor hfactor_memWkp hfactor_ae_zero
  exact ⟨hm, C, hC, hb⟩

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

end
