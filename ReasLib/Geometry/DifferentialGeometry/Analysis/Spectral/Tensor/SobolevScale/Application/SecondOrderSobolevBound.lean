/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.CovariantDifferentialOperator
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Composition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder


noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.Connection

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- In dimension three, two derivatives of the coefficient suffice for
multiplication on each integer Sobolev space up to order two. -/
theorem appHs_norm_of_secondOrderJet
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (b c m : ℕ) (hm : m ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ : SmoothCcTensor g b c) (A : ℝ), 0 ≤ A →
      covariantJetNormSq g 2 Φ ≤ A ^ 2 → ‖appHs g b c m Φ‖ ≤ C * A := by
  interval_cases m
  · obtain ⟨C, hC, h⟩ := appHs_uniform g b c 0
    obtain ⟨K, hK, hpt⟩ :=
      exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g b c
    refine ⟨C * K, mul_nonneg hC hK, fun Φ A hA hΦ => ?_⟩
    have ht := h Φ (fun _ => (K * A) ^ 2) (fun _ _ => sq_nonneg _) (by
      intro i hi x
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [iteratedCovGrad_zero, mul_pow]
      have hp := hpt Φ x
      rw [hDim] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left hΦ (sq_nonneg _)))
    simpa only [Nat.zero_add, Finset.sum_range_one, Real.sqrt_sq (mul_nonneg hK hA), mul_assoc] using ht
  · obtain ⟨C, hC, h⟩ := operator_field_composition_h2_h1_to_h1_bound hDim g 0 b c
    refine ⟨C, hC, fun Φ A hA hΦ => ?_⟩
    unfold appHs
    refine LinearMap.opNorm_extendOfNorm_le (ccToHsLin_dense g b (by positivity))
      (mul_nonneg hC hA) (fun W => ?_)
    have hsq : covariantJetNormSq g 1 W ≤ ‖ccTensorToHs g b (1 : ℕ) W‖ ^ 2 := by
      rw [Nat.cast_one, cc_h1_jet_sq]
      simp only [covariantJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero,
        iteratedCovGrad_succ, iteratedCovGrad_zero, zero_add]
      exact le_rfl
    let Y := operatorFieldApply g b c Φ W
    change ‖ccTensorToHs g c (1 : ℕ) Y‖ ≤ C * A * ‖ccTensorToHs g b (1 : ℕ) W‖
    have heq : ‖ccTensorToHs g c (1 : ℕ) Y‖ = ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 c)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [Nat.cast_one, cc_h1_jet_sq, smooth_cc_tensor_h1_norm_sq_eq_covariant_jet]
    exact heq.le.trans (h Φ W A _ hA (norm_nonneg _) hΦ hsq)
  · obtain ⟨Csp, hCsp, hsp⟩ := hs_le_jet g c 2
    obtain ⟨Cin, hCin, hin⟩ := hs2_low2 g b
    obtain ⟨Capp, hCapp, happ⟩ := operator_field_composition_h2_h2_to_h2_bound hDim g 0 b c
    refine ⟨Csp * Real.sqrt 3 * Capp * Cin, by positivity, fun Φ A hA hΦ => ?_⟩
    unfold appHs
    refine LinearMap.opNorm_extendOfNorm_le (ccToHsLin_dense g b (by positivity))
      (mul_nonneg (by positivity) hA) (fun W => ?_)
    let Y := operatorFieldApply g b c Φ W
    let B := Cin * ‖ccTensorToHs g b (2 : ℝ) W‖
    have hB : 0 ≤ B := mul_nonneg hCin (norm_nonneg _)
    have hy := happ Φ W A B hA hB hΦ (hin W)
    have hsum : (∑ i ∈ Finset.range 3, ‖iteratedCovGrad g 0 c i Y‖) ≤
        Real.sqrt 3 * (Capp * A * B) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range 3)
        (f := fun i => ‖iteratedCovGrad g 0 c i Y‖)
      rw [Finset.card_range, Nat.cast_ofNat] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hy (by norm_num))
    refine (hsp Y).trans ((mul_le_mul_of_nonneg_left hsum hCsp).trans_eq ?_)
    change Csp * (Real.sqrt 3 * (Capp * A * B)) =
      Csp * Real.sqrt 3 * Capp * Cin * A * ‖ccTensorToHs g b (2 : ℝ) W‖
    unfold B
    ring

/-- An H² coefficient controls a differential operator of arbitrary order
provided the input has enough derivatives. -/
theorem covariantDifferentialOperatorHs_norm_of_secondOrderJet
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (s c j k : ℕ) (hk : k ≤ 2) {σ : ℝ} (h : ((k + j : ℕ) : ℝ) ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ : SmoothCcTensor g (s + j) c) (A : ℝ), 0 ≤ A →
      covariantJetNormSq g 2 Φ ≤ A ^ 2 →
        ‖covariantDifferentialOperatorHs g s c j k h Φ‖ ≤ C * A := by
  obtain ⟨C, hC, hΦ⟩ := appHs_norm_of_secondOrderJet hDim g (s + j) c k hk
  let D := iterCovGradHs g s j k h
  refine ⟨C * ‖D‖, by positivity, fun Φ A hA hjet => ?_⟩
  refine ((appHs g (s + j) c k Φ).opNorm_comp_le D).trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hΦ Φ A hA hjet) (norm_nonneg _)

/-- Smooth inputs may be measured in any admissible source order and
the output in any weaker Sobolev norm. -/
theorem exists_ccTensorToHs_operatorFieldApply_iteratedCovGrad_le
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (s c j k : ℕ) (hk : k ≤ 2) {σ τ : ℝ}
    (hσ : ((k + j : ℕ) : ℝ) ≤ σ) (hτ : τ ≤ (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + j) c) (U : SmoothCcTensor g 0 s)
        (A : ℝ), 0 ≤ A → covariantJetNormSq g 2 Φ ≤ A ^ 2 →
        ‖ccTensorToHs g c τ
          (operatorFieldApply g (s + j) c Φ (iteratedCovGrad g 0 s j U))‖ ≤
          C * A * ‖ccTensorToHs g s σ U‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    covariantDifferentialOperatorHs_norm_of_secondOrderJet hDim g s c j k hk hσ
  refine ⟨C, hC, fun Φ U A hA hΦ => (ccToHs_norm_mono g c hτ _).trans ?_⟩
  rw [← covariantDifferentialOperatorHs_apply_ccTensorToHs g s c j k hσ]
  exact ((covariantDifferentialOperatorHs g s c j k hσ Φ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hbound Φ A hA hΦ) (norm_nonneg _))

end DifferentialGeometry.Analysis.Spectral

end
