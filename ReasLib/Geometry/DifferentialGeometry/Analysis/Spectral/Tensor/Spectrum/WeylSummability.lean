/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.Sublevel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.ProjectorTraceBounds
open DifferentialGeometry.Analysis.Sobolev.CSupTensor
    DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def weylSobolevExp : ℕ := 2 * (2 * (Module.finrank ℝ E / 2 + 1))

lemma weylSobolevExp_gt_finrank :
    Module.finrank ℝ E < weylSobolevExp (E := E) := by
  unfold weylSobolevExp; omega

end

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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma weylSobolevExp_eq_mercerSobolevExp :
    weylSobolevExp (E := E) = Spectral.Mercer.mercerSobolevExp (E := E) := rfl

theorem eigenProjector_card_le_sobolev (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 < K ∧ ∀ Λ : ℝ,
      (Nat.card {i : TensorEigenIdx (I := I) (M := M) g 0 2 |
        1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ} : ℝ) ≤
        K * (1 + Λ) ^ ((weylSobolevExp (E := E) : ℕ) : ℝ) :=
  Spectral.Mercer.eigenProjector_card_le_mercer (I := I) (M := M) g

theorem tensorEigen_counting_le (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 < K ∧ ∀ Λ : ℝ,
      (Nat.card {i : TensorEigenIdx (I := I) (M := M) g 0 2 |
        1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ} : ℝ) ≤
        K * Λ ^ ((weylSobolevExp (E := E) : ℕ) : ℝ) := by
  obtain ⟨K, hK, hKbound⟩ := eigenProjector_card_le_sobolev (I := I) (M := M) g
  set p : ℝ := ((weylSobolevExp (E := E) : ℕ) : ℝ) with hp_def
  have hp0 : 0 ≤ p := by positivity
  have hpow_nonneg : ∀ Λ : ℝ, 0 ≤ Λ ^ p := by
    intro Λ; rw [hp_def, Real.rpow_natCast, weylSobolevExp, pow_mul]; positivity
  refine ⟨K * 2 ^ p, by positivity, fun Λ => ?_⟩
  by_cases hΛ : 1 < Λ
  · have h1 : (1 + Λ) ^ p ≤ (2 * Λ) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp0
    have h2 : (2 * Λ) ^ p = 2 ^ p * Λ ^ p :=
      Real.mul_rpow (by norm_num) (by linarith)
    calc (Nat.card {i : TensorEigenIdx (I := I) (M := M) g 0 2 |
              1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ} : ℝ)
        ≤ K * (1 + Λ) ^ p := hKbound Λ
      _ ≤ K * (2 * Λ) ^ p := mul_le_mul_of_nonneg_left h1 hK.le
      _ = K * (2 ^ p * Λ ^ p) := by rw [h2]
      _ = K * 2 ^ p * Λ ^ p := by ring
  · have hΛ' : Λ ≤ 1 := not_lt.mp hΛ
    have hempty : {i : TensorEigenIdx (I := I) (M := M) g 0 2 |
        1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have := tensor_lambda_nonneg (I := I) (M := M) i
      linarith
    rw [hempty, Nat.card_coe_set_eq, Set.ncard_empty, Nat.cast_zero]
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
    have := hpow_nonneg Λ
    positivity

theorem tensorEigen_one_add_lambda_growth (g : SmoothRiemannianMetric I M) :
    ∃ (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℕ) (C : ℝ),
      Function.Injective φ ∧ 0 < C ∧
        ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
          C * ((φ i : ℝ) + 1) ^ (1 / ((weylSobolevExp (E := E) : ℕ) : ℝ)) ≤
            1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
  obtain ⟨K, hK, hcount⟩ := tensorEigen_counting_le g
  obtain ⟨φ, hinj, _, hgrowth⟩ := MeasureTheory.exists_injective_nat_of_card_lt
    (fun i => le_add_of_nonneg_right (tensor_lambda_nonneg i))
    (by unfold weylSobolevExp; positivity : 0 < (weylSobolevExp (E := E) : ℝ)) hK
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 2) (fun R _ => hcount R)
  exact ⟨φ, _, hinj, Real.rpow_pos_of_pos hK _, hgrowth⟩

/-- The same Weyl constant controls the Sobolev trace at every exponent above
the counting exponent. The dependence on the distance to the endpoint is explicit. -/
theorem tensorEigen_tsum_negpow_le (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, (weylSobolevExp (E := E) : ℝ) < s →
      Summable (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
        tensorSobolevWeight i (-s)) ∧
      (∑' i : TensorEigenIdx (I := I) (M := M) g 0 2, tensorSobolevWeight i (-s)) ≤
        K * (s / (s - weylSobolevExp (E := E))) := by
  obtain ⟨K, hK, hcount⟩ := tensorEigen_counting_le g
  refine ⟨K, hK, fun s hs => ?_⟩
  exact MeasureTheory.tsum_rpow_neg_le_of_card_lt
    (fun i => le_add_of_nonneg_right (tensor_lambda_nonneg i))
    (by positivity) hs hK.le (tensorEigenIdx_one_add_lambda_lt_finite g 0 2)
    (fun R _ => hcount R)

theorem tensorEigen_summable_negpow (g : SmoothRiemannianMetric I M) (s : ℝ)
    (hs : ((weylSobolevExp (E := E) : ℕ) : ℝ) < s) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
      tensorSobolevWeight (I := I) (M := M) i (-s)) := by
  obtain ⟨_, _, h⟩ := tensorEigen_tsum_negpow_le g
  exact (h s hs).1

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry

end
