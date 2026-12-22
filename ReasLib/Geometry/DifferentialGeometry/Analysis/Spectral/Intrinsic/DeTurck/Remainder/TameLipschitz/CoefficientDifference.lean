/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.TameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.PathIntegralDeviation

/-! # The Ricci–DeTurck remainder on arbitrary two-tensors

The metric perturbation sees only the symmetric part. The connection
Laplacian is linear on the full space, so the estimate on symmetric tensors
extends by controlling its two contributions to the difference.
-/

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (ccTensor02Symm ccTensor02Symm_sub)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem deTurckRemainderDiff_iteratedCovGradSum_ballLipschitz
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        (∑ q ∈ Finset.range (a + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 q
              (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
                deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ')‖ ^ 2) ≤
          C * ∑ i ∈ Finset.range (a + 2 + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 := by
  obtain ⟨Λ, Γ, hΛ, hΓ, hcoeff⟩ :=
    deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_fibreWeighted_ballUniform_of_symm
      g₀ g_bg a ha_super hR (max_lt hδ₀ zero_lt_one) (le_max_right δ₀ 0)
  obtain ⟨K, hK, hop⟩ := exists_secondOrder_operatorFieldApply_tame g₀ 2 2 a (by omega)
  obtain ⟨B, hB, hlap⟩ := exists_iteratedCovGrad_rawConnLap_le_sqrt_sum_sq g₀ 2 a
  let C := K * (Γ + Λ) * 2 + B + B
  refine ⟨(a + 1 : ℕ) * C ^ 2, by positivity, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hT hT'
  have hlt := lt_of_le_of_lt hδ_le hδ₀
  have hlt' := lt_of_le_of_lt hδ'_le hδ₀
  let S := ccTensor02Symm g₀ T
  let S' := ccTensor02Symm g₀ T'
  have hs := fiberwiseOperatorNormBound_of_tensorSymmetrization g₀ T hδ
  have hs' := fiberwiseOperatorNormBound_of_tensorSymmetrization g₀ T' hδ'
  obtain ⟨A₀, A₁, A₂, hid, h₀, h₁, h₂, hj₀, hj₁, hj₂⟩ :=
    hcoeff S S' (hδ_le.trans (le_max_left _ _)) hs (hδ'_le.trans (le_max_left _ _)) hs'
      (smoothCcTensorBilinForm_ccTensor02Symm_symm g₀ T)
      (smoothCcTensorBilinForm_ccTensor02Symm_symm g₀ T')
      zero_le_one zero_le_one
      (metricCauchySchwarzBound_mono g₀ _ hlt.le hs)
      (metricCauchySchwarzBound_mono g₀ _ hlt'.le hs')
      (fun i hi => (norm_iteratedCovGrad_tensorSymmetrization_le g₀ T i).trans (hT i hi))
      (fun i hi => (norm_iteratedCovGrad_tensorSymmetrization_le g₀ T' i).trans (hT' i hi))
  rw [deTurckSmoothRemainderDiff_eq_termDiff_sub_connLapDiff,
    deTurckRHSTermG0_ccTensor02Symm_eq g₀ g_bg T hlt hδ hlt hs,
    deTurckRHSTermG0_ccTensor02Symm_eq g₀ g_bg T' hlt' hδ' hlt' hs'] at hid
  rw [deTurckSmoothRemainderDiff_eq_termDiff_sub_connLapDiff, sub_eq_iff_eq_add.mp hid]
  let H := Real.sqrt (covariantJetNormSq g₀ (a + 2) (T - T'))
  have hsH : Real.sqrt (covariantJetNormSq g₀ (a + 2) (S - S')) ≤ H := by
    dsimp only [S, S']
    rw [← ccTensor02Symm_sub]
    exact Real.sqrt_le_sqrt (covariantJetNormSq_tensorSymmetrization_le g₀ (a + 2) (T - T'))
  have hsL : Real.sqrt (covariantJetNormSq g₀ (a + 1) (S - S')) ≤ H :=
    (Real.sqrt_le_sqrt (covariantJetNormSq_mono g₀ (Nat.le_succ (a + 1)) (S - S'))).trans hsH
  rw [max_self] at h₂
  refine le_trans (b := ∑ _q ∈ Finset.range (a + 1), (C * H) ^ 2) (Finset.sum_le_sum ?_) ?_
  · intro q hq
    have hqa := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    have hsym := hop (S - S') A₀ A₁ A₂ hΓ hΛ zero_le_one h₀ h₁
      h₂ hj₀ hj₁ hj₂ q hqa
    rw [one_mul] at hsym
    have hsym' := hsym.trans (mul_le_mul_of_nonneg_left (add_le_add hsH hsL)
      (mul_nonneg hK (add_nonneg hΓ hΛ)))
    have hsLap := (hlap (S - S') q hqa).trans (mul_le_mul_of_nonneg_left hsH hB)
    rw [iteratedCovGrad_sub, iteratedCovGrad_add]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hsym' hsLap)) (hlap (T - T') q hqa)).trans ?_)
    change K * (Γ + Λ) * (H + H) + B * H + B * H ≤ C * H
    dsimp only [C]
    linarith
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, ← mul_assoc,
      show H ^ 2 = covariantJetNormSq g₀ (a + 2) (T - T') from
        Real.sq_sqrt (covariantJetNormSq_nonneg g₀ _)]

end DifferentialGeometry.Analysis.Spectral

end
