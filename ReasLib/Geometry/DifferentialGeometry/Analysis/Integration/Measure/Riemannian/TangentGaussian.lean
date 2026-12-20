/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.GaussianTail
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PointwiseInner.DualMetric

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Integral.Measure

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold

open DifferentialGeometry.Analysis.Parabolic.Euclidean

universe u uH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem exists_uniform_tangent_gaussian_tail_of_finrank_eq {n : ℕ}
    (hn : Module.finrank ℝ E = n) (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
      (g : SmoothRiemannianMetric I X) (x : X),
      ∫⁻ Z : E in {Z | R < Real.sqrt (g.inner x Z Z)},
        ENNReal.ofReal ((Real.pi ^ ((n : ℝ) / 2))⁻¹ *
          Real.sqrt (Matrix.of fun i k : Fin (Module.finrank ℝ E) =>
            g.inner x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)).det *
          Real.exp (-g.inner x Z Z)) ∂(modelHaar (E := E)) ≤ eps := by
  classical
  subst hn
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    refine ⟨0, le_rfl, fun g x => ?_⟩
    have hempty : {Z : E | 0 < Real.sqrt (g.inner x Z Z)} = ∅ := by
      ext Z
      rw [Subsingleton.elim Z 0]
      change 0 < Real.sqrt ((g.inner x : E →L[ℝ] E →L[ℝ] ℝ) 0 0) ↔ False
      simp
    simpa only [hempty, Measure.restrict_empty, lintegral_zero_measure] using heps.le
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
  obtain ⟨R, hR, htail⟩ := gaussianPosDef_uniform_tail
    (n := Fin (Module.finrank ℝ E)) eps heps
  refine ⟨R, hR, fun {H} _ {I} {X} _ _ _ g x => ?_⟩
  let A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i k => g.inner x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
  have hA : A.PosDef := by
    rw [show A = _ from DifferentialGeometry.TensorMetric.matrix_inner_chartModelBasis g x]
    exact DifferentialGeometry.TensorMetric.gramMatrixAt_posDef (I := I) (M := X) g x
  let e := toEuclidean (E := E)
  let sE : Set E := {Z | R < Real.sqrt (g.inner x Z Z)}
  let sU : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    {y | R < Real.sqrt (inner ℝ y
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y))}
  let dens : E → ℝ≥0∞ := fun Z => ENNReal.ofReal ((Real.pi ^
    ((Module.finrank ℝ E : ℝ) / 2))⁻¹ * Real.sqrt A.det * Real.exp (-g.inner x Z Z))
  let G : E → ℝ≥0∞ := sE.indicator dens
  have hsE : MeasurableSet sE := by
    change MeasurableSet {Z : E | R < Real.sqrt ((g.inner x : E →L[ℝ] E →L[ℝ] ℝ) Z Z)}
    exact measurableSet_lt measurable_const (by fun_prop)
  have hsU : MeasurableSet sU :=
    measurableSet_lt measurable_const (by fun_prop)
  have hquad : ∀ y, g.inner x (e.symm y) (e.symm y) =
      inner ℝ y (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y) := by
    intro y
    have h := DifferentialGeometry.TensorMetric.inner_gramMatrixAt g x (e.symm y) (e.symm y)
    rw [← DifferentialGeometry.TensorMetric.matrix_inner_chartModelBasis] at h
    simp only [e, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hpoint : ∀ y, G (e.symm y) =
      sU.indicator (fun z => ENNReal.ofReal
        ((Real.pi ^ ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) / 2))⁻¹ *
          Real.sqrt A.det * Real.exp (-inner ℝ z
            (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A z)))) y := by
    intro y
    have hmem : e.symm y ∈ sE ↔ y ∈ sU := by
      change R < Real.sqrt (g.inner x (e.symm y) (e.symm y)) ↔ _
      rw [hquad]
      rfl
    by_cases hy : y ∈ sU
    · simp only [G, Set.indicator_of_mem (hmem.2 hy), Set.indicator_of_mem hy, dens, hquad,
        Fintype.card_fin]
    · simp only [G, Set.indicator_of_notMem (fun h => hy (hmem.1 h)),
        Set.indicator_of_notMem hy]
  calc
    ∫⁻ Z : E in sE, dens Z ∂(modelHaar (E := E)) = ∫⁻ Z : E, G Z ∂(modelHaar (E := E)) := by
      rw [← lintegral_indicator hsE]
    _ = ∫⁻ y, G (e.symm y) ∂(Measure.map e (modelHaar (E := E))) := by
      symm
      refine (e.toHomeomorph.measurableEmbedding.lintegral_map _).trans ?_
      refine lintegral_congr fun Z => ?_
      change G (e.symm (e Z)) = G Z
      rw [ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫⁻ y, G (e.symm y)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
      rw [map_toEuclidean_modelHaar_eq_volume (E := E)]
    _ = ∫⁻ y in sU, ENNReal.ofReal
          ((Real.pi ^ ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) / 2))⁻¹ *
            Real.sqrt A.det * Real.exp (-inner ℝ y
              (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y))) ∂volume := by
      rw [← lintegral_indicator hsU]
      exact lintegral_congr hpoint
    _ ≤ eps := htail A hA

theorem exists_uniform_tangent_gaussian_tail_three (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {X : Type u} [TopologicalSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X]
      (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) X) (x : X),
      ∫⁻ Z : EuclideanSpace ℝ (Fin 3) in {Z | R < Real.sqrt (g.inner x Z Z)},
        ENNReal.ofReal ((Real.pi ^ ((3 : ℝ) / 2))⁻¹ *
          Real.sqrt (Matrix.of fun i k :
              Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) =>
            g.inner x
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis
                (EuclideanSpace ℝ (Fin 3)) i)
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis
                (EuclideanSpace ℝ (Fin 3)) k)).det *
          Real.exp (-g.inner x Z Z)) ∂(modelHaar (E := EuclideanSpace ℝ (Fin 3))) ≤ eps := by
  obtain ⟨R, hR, htail⟩ := exists_uniform_tangent_gaussian_tail_of_finrank_eq.{u, 0}
    (E := EuclideanSpace ℝ (Fin 3)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) eps heps
  exact ⟨R, hR, fun g x => by exact_mod_cast htail g x⟩

end DifferentialGeometry.Integral.Measure
