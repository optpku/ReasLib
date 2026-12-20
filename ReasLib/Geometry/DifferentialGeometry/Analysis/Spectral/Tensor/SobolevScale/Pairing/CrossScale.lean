/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_mid_eq_sqrt_mul_sqrt
    (i : TensorEigenIdx (I := I) (M := M) g r s) (a : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (a + 1) =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i (a + 2)) *
        Real.sqrt (tensorSobolevWeight (I := I) (M := M) i a) := by
  exact tensorSobolevWeight_eq_sqrt_mul_sqrt i (by ring)

omit [NeZero (Module.finrank ℝ E)] in
lemma hasSum_crossPairing (v : TensorHs g r s (a + 2)) (w : TensorHs g r s a) :
    HasSum (fun i => tensorSobolevWeight i (a + 1) * (v.coeff i * w.coeff i))
      (inner ℝ (TensorHs.rescaleToL2 v) (TensorHs.rescaleToL2 w)) :=
  (TensorHs.coordinates (g := g) (r := r) (s := s) (σ := a + 2)).hasSum_cross
    (TensorHs.coordinates (σ := a)) (fun i => tensorSobolevWeight_mid_eq_sqrt_mul_sqrt i a) v w

omit [NeZero (Module.finrank ℝ E)] in
theorem sum_abs_crossPairing_le (v : TensorHs g r s (a + 2)) (w : TensorHs g r s a)
    (S : Finset (TensorEigenIdx g r s)) :
    ∑ i ∈ S, |tensorSobolevWeight i (a + 1) * (v.coeff i * w.coeff i)| ≤ ‖v‖ * ‖w‖ :=
  (TensorHs.coordinates (g := g) (r := r) (s := s) (σ := a + 2)).sum_abs_cross_le
    TensorHs.norm_sq_eq_tsum (TensorHs.coordinates (σ := a)) TensorHs.norm_sq_eq_tsum
    (fun i => tensorSobolevWeight_mid_eq_sqrt_mul_sqrt i a) v w S

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_summable
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i (a + 1) * (v.coeff i * w.coeff i)) := by
  exact (hasSum_crossPairing v w).summable

def crossPairing
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) : ℝ :=
  ∑' i, tensorSobolevWeight (I := I) (M := M) i (a + 1) * (v.coeff i * w.coeff i)

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_eq_inner_rescale
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) :
    crossPairing (I := I) (M := M) v w =
      (inner ℝ (TensorHs.rescaleToL2 (I := I) (M := M) v)
        (TensorHs.rescaleToL2 (I := I) (M := M) w) : ℝ) := by
  exact (hasSum_crossPairing v w).tsum_eq

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_eq_inner_rescaleEquiv (v : TensorHs g r s (a + 2)) (w : TensorHs g r s a) :
    crossPairing v w = inner ℝ (TensorHs.rescaleEquivL2 v) (TensorHs.rescaleEquivL2 w) :=
  crossPairing_eq_inner_rescale v w

omit [NeZero (Module.finrank ℝ E)] in
theorem crossPairing_inclusion (v : TensorHs g r s (a + 2)) (w : TensorHs g r s (a + 1)) :
    crossPairing v (tensorHsInclusion (by linarith : a ≤ a + 1) w) =
      inner ℝ (tensorHsInclusion (by linarith : a + 1 ≤ a + 2) v) w := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_add_left
    (v v' : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) :
    crossPairing (I := I) (M := M) (v + v') w =
      crossPairing (I := I) (M := M) v w + crossPairing (I := I) (M := M) v' w := by
  simp only [crossPairing_eq_inner_rescaleEquiv, map_add, inner_add_left]

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_add_right
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w w' : TensorHs (I := I) (M := M) g r s a) :
    crossPairing (I := I) (M := M) v (w + w') =
      crossPairing (I := I) (M := M) v w + crossPairing (I := I) (M := M) v w' := by
  simp only [crossPairing_eq_inner_rescaleEquiv, map_add, inner_add_right]

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_smul_left (c : ℝ)
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) :
    crossPairing (I := I) (M := M) (c • v) w =
      c * crossPairing (I := I) (M := M) v w := by
  simp only [crossPairing_eq_inner_rescaleEquiv, map_smul, real_inner_smul_left]

omit [NeZero (Module.finrank ℝ E)] in
lemma crossPairing_smul_right (c : ℝ)
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) :
    crossPairing (I := I) (M := M) v (c • w) =
      c * crossPairing (I := I) (M := M) v w := by
  simp only [crossPairing_eq_inner_rescaleEquiv, map_smul, real_inner_smul_right]

omit [NeZero (Module.finrank ℝ E)] in
theorem abs_crossPairing_le
    (v : TensorHs (I := I) (M := M) g r s (a + 2))
    (w : TensorHs (I := I) (M := M) g r s a) :
    |crossPairing (I := I) (M := M) v w| ≤ ‖v‖ * ‖w‖ := by
  rw [crossPairing_eq_inner_rescaleEquiv]
  simpa only [LinearIsometryEquiv.norm_map] using
    abs_real_inner_le_norm (TensorHs.rescaleEquivL2 v) (TensorHs.rescaleEquivL2 w)

omit [NeZero (Module.finrank ℝ E)] in
theorem crossPairing_self_eq_normSq
    (v : TensorHs (I := I) (M := M) g r s (a + 2)) :
    crossPairing (I := I) (M := M) v
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) v) =
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith) v‖ ^ 2 := by
  rw [TensorHs.norm_sq_eq_tsum]
  unfold crossPairing
  refine tsum_congr (fun i => ?_)
  rw [tensorHsInclusion_coeff_apply, tensorHsInclusion_coeff_apply, sq]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_norm_sq_le
    (v : TensorHs (I := I) (M := M) g r s (a + 2)) :
    ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) v‖ ^ 2 ≤
      ‖v‖ *
        ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) v‖ := by
  rw [← crossPairing_self_eq_normSq (I := I) (M := M) v]
  refine le_trans (le_abs_self _) ?_
  exact abs_crossPairing_le (I := I) (M := M) v
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) v)

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

end
