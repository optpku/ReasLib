/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.GaussianTail
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.SourceGaussian

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff ENNReal Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_tail_tendsto_zero
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    Tendsto
      (fun R : Real ↦
        ∫⁻ Z : E in
          {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
          ENNReal.ofReal (lSourceGaussian S T x Z)
            ∂(modelHaar (E := E)))
      atTop (nhds 0) := by
  apply tendsto_setLIntegral_gt_atTop ((lSourceGaussian_mass S T x).trans_ne ENNReal.one_ne_top)
  exact Continuous.measurable (by fun_prop)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_uniform_tail (eps : ENNReal) (heps : 0 < eps) :
    ∃ R : Real, 0 ≤ R ∧
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
        (T : Real) (x : M),
        (∫⁻ Z : E in
            {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
            ENNReal.ofReal (lSourceGaussian S T x Z)
              ∂(modelHaar (E := E))) ≤ eps := by
  obtain ⟨R, hR, htail⟩ := gaussianPosDef_uniform_tail
    (n := Fin (Module.finrank ℝ E)) eps heps
  refine ⟨R, hR, ?_⟩
  intro D S T x
  let A := lSourceGram S T x
  let q := fun y ↦ inner ℝ y (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y)
  have hq : ∀ Z, q (toEuclidean Z) = (S.base.metric T).inner x Z Z :=
    lSourceGram_quadraticForm S T x
  have h := (measurePreserving_toEuclidean_modelHaar (E := E)).setLIntegral_comp_preimage_emb
    (toEuclidean (E := E)).toHomeomorph.measurableEmbedding
    (fun y ↦ ENNReal.ofReal
      (((Real.pi : ℝ) ^ (Fintype.card (Fin (Module.finrank ℝ E)) / 2 : ℝ))⁻¹ *
        Real.sqrt A.det * Real.exp (-q y)))
    {y | R < Real.sqrt (q y)}
  have hbound := h.trans_le (htail A (lSourceGram_posDef S T x))
  have hset : (toEuclidean (E := E)) ⁻¹' {y | R < Real.sqrt (q y)} =
      {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)} := by
    ext Z
    change (R < Real.sqrt (q (toEuclidean Z))) ↔ (R < Real.sqrt ((S.base.metric T).inner x Z Z))
    rw [hq]
  rw [hset, Fintype.card_fin] at hbound
  exact hbound

end DifferentialGeometry.PDE.RicciFlow.Perelman
