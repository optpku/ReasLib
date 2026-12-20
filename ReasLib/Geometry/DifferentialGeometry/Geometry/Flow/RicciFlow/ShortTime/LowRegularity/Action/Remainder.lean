/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.MetricPath
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.QuadraticJets
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScale

/-!
# Sobolev estimates for the lower-order Ricci–DeTurck action
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open LieCorrectionZeroFiberOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]
  [sigmaCompactSpace : SigmaCompactSpace M]

open RicciDeTurckLowOrder

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
private theorem jet_term_le
    (g : SmoothRiemannianMetric I M) {r s q m : ℕ}
    (hqm : q ≤ m) (S : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r s q S‖ ^ 2 ≤
      covariantJetNormSq (I := I) (M := M) g m S := by
  unfold covariantJetNormSq
  exact Finset.single_le_sum
    (fun j _ => sq_nonneg
      ‖iteratedCovGrad (I := I) g r s j S‖)
    (Finset.mem_range.mpr (by omega))

omit [BoundarylessManifold I M] in
private theorem jet2_fiber
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : SmoothCcTensor g r s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g r s x
            (A.toSection x) ≤
          C ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 A := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g r s
  refine ⟨C, hC, ?_⟩
  intro A x
  have hrange :
      Finset.range (Module.finrank ℝ E / 2 + 2) =
        Finset.range 3 := by
    rw [hDim]
  have h := hbound A x
  rw [hrange] at h
  simpa only [covariantJetNormSq, Nat.reduceAdd] using h

private theorem trace_h2_rf
    (p : ℕ) (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (σ : Equiv.Perm (Fin (p + 2))),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ p σ) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  classical
  let _ : IsFiniteMeasure
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨C, hC0, hC⟩ :=
    trace_grid_uniform (I := I) (M := M) p hδ₀
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨G, hG0, hG⟩ :=
    antidiagonalTupleGrid_integral_radiusFree
      (I := I) (M := M) g hΛ₀0
  let K : ℝ :=
    ∑ q ∈ Finset.range 3,
      C q * ∑ k ∈ Finset.range (q + 1), G k
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    exact Finset.sum_nonneg fun q _ =>
      mul_nonneg (hC0 q) (Finset.sum_nonneg fun k _ => hG0 k)
  refine ⟨K, hK0, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ σ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  have hAG : ∀ k : ℕ,
      MeasureTheory.Integrable
          (fun x => Combinatorics.antidiagonalTupleGrid
            (fun j => riemannianFiberNormSq
              (I := I) (M := M) g 0 (2 + j) x
              ((iteratedCovGrad (I := I) g 0 2 j P).toSection x)) k)
          (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        (∫ x, Combinatorics.antidiagonalTupleGrid
            (fun j => riemannianFiberNormSq
              (I := I) (M := M) g 0 (2 + j) x
              ((iteratedCovGrad (I := I) g 0 2 j P).toSection x)) k
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          G k *
            (1 + ‖iteratedCovGrad (I := I) g 0 2 k P‖ ^ 2) := by
    intro k
    have hexpand :
        (fun x => Combinatorics.antidiagonalTupleGrid
          (fun j => riemannianFiberNormSq
            (I := I) (M := M) g 0 (2 + j) x
            ((iteratedCovGrad (I := I) g 0 2 j P).toSection x)) k) =
          (fun x => ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq
                  (I := I) (M := M) g 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g 0 2
                    (e m) P).toSection x)) := by
      funext x
      rw [Combinatorics.antidiagonalTupleGrid]
    rw [hexpand]
    exact hG P hsup k
  have hper : ∀ q : ℕ, q ≤ 2 →
      ‖iteratedCovGrad (I := I) g (p + 2) p q
          (reindexedPureTrace g g₁ p σ)‖ ^ 2 ≤
        (C q * ∑ k ∈ Finset.range (q + 1), G k) *
          (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
    intro q hq
    let W : M → ℝ := fun x =>
      ∑ k ∈ Finset.range (q + 1),
        Combinatorics.antidiagonalTupleGrid
          (fun j => riemannianFiberNormSq
            (I := I) (M := M) g 0 (2 + j) x
            ((iteratedCovGrad (I := I) g 0 2 j P).toSection x)) k
    have hWint : MeasureTheory.Integrable W
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [W]
      exact MeasureTheory.integrable_finsetSum _
        (fun k _ => (hAG k).1)
    have hCWint : MeasureTheory.Integrable
        (fun x => C q * W x)
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hWint.const_mul _
    have hnorm :=
      normSq_le_integral_of_pointwise_fiberNormSq_le_rs
        (I := I) (M := M) g (p + 2) (p + q)
        (iteratedCovGrad (I := I) g (p + 2) p q
          (reindexedPureTrace g g₁ p σ))
        (fun x => C q * W x) hCWint
        (fun x => by
          simpa only [W] using
            hC g g₁ P htie hδ_le hδ0 hδ σ q x)
    rw [MeasureTheory.integral_const_mul] at hnorm
    refine le_trans hnorm ?_
    have hWbd : (∫ x, W x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
        (∑ k ∈ Finset.range (q + 1), G k) *
          (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      dsimp only [W]
      rw [MeasureTheory.integral_finsetSum _
        (fun k _ => (hAG k).1), Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      refine le_trans (hAG k).2 ?_
      apply mul_le_mul_of_nonneg_left _ (hG0 k)
      have hkq : k ≤ q := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hterm :=
        jet_term_le (I := I) (M := M) g
          (le_trans hkq hq) P
      linarith
    calc
      C q * (∫ x, W x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g))
          ≤ C q * ((∑ k ∈ Finset.range (q + 1), G k) *
            (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
        mul_le_mul_of_nonneg_left hWbd (hC0 q)
      _ = (C q * ∑ k ∈ Finset.range (q + 1), G k) *
          (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by ring
  unfold covariantJetNormSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun q hq =>
    hper q (by
      have : q < 3 := Finset.mem_range.mp hq
      omega)

private theorem conn_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) g₁ g) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  classical
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Flow, hFlow0, hFlow⟩ :=
    connectionDifferenceSection_lowOrder_jetL2_radiusFree
      (I := I) (M := M) g
        (2 * Module.finrank ℝ E + 10) hδ₀ hΛ₀0
  refine ⟨Flow 2, hFlow0 2, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    hFlow g₁ P htie hδ_le hδ0 hδ hsup 2 (by omega)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem app_quad
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g 2 2) (W : SmoothCcTensor g 0 2)
        (B R A : ℝ), 0 ≤ B → 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 Φ ≤ (B * A ^ 2) ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
          (C * B * R * A ^ 2) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  let C : ℝ := Real.sqrt Ca
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro Φ W B R A hB hR hA hΦ hW
  have hW0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 W :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
        Ca * (B * A ^ 2) ^ 2 * R ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W := by
            simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using happ Φ W
      _ ≤ Ca * (B * A ^ 2) ^ 2 * R ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hΦ hCa) hW
          hW0
          (mul_nonneg hCa (sq_nonneg (B * A ^ 2)))
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
      Ca * (B * A ^ 2) ^ 2 * R ^ 2 := hraw
    _ = (C * B * R * A ^ 2) ^ 2 := by
      rw [show Ca = C ^ 2 by
        simpa only [C] using (Real.sq_sqrt hCa).symm]
      ring

private theorem fourtrace_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciCometricFourTraceCastG0 (I := I) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  classical
  obtain ⟨K₀, hK₀, htrace⟩ :=
    trace_h2_rf (I := I) (M := M) 2 g hδ₀0 hδ₀
  refine ⟨4 * K₀, mul_nonneg (by norm_num) hK₀, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have h := htrace g₁ P hP htie hδ_le hδ0 hδ (Equiv.refl (Fin 4))
  rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at h
  refine (covariantJetNormSq_ricciFourTraceCombination_le g 2 (pureTrace g g₁ 2)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private def H2Poly
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s : ℕ} (n : ℕ) (K : ℝ) (S : SmoothCcTensor g r s) : Prop :=
  0 ≤ K ∧
    covariantJetNormSq (I := I) (M := M) g 2 S ≤
      K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_const
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s : ℕ} (S : SmoothCcTensor g r s) :
    H2Poly (I := I) (M := M) g P 0
      (covariantJetNormSq (I := I) (M := M) g 2 S) S := by
  refine ⟨covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g S, ?_⟩
  rw [pow_zero, mul_one]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem hp_add
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n : ℕ} {A B : ℝ}
    {S T : SmoothCcTensor g r s}
    (hS : H2Poly (I := I) (M := M) g P n A S)
    (hT : H2Poly (I := I) (M := M) g P n B T) :
    H2Poly (I := I) (M := M) g P n
      (2 * (A + B)) (S + T) := by
  have hX0 : 0 ≤
      (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n :=
    pow_nonneg (by
      linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g P]) n
  refine ⟨mul_nonneg (by norm_num) (add_nonneg hS.1 hT.1), ?_⟩
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (S + T) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 S +
          covariantJetNormSq (I := I) (M := M) g 2 T) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 S T
    _ ≤ 2 * (A *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n +
        B * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n) :=
      mul_le_mul_of_nonneg_left (add_le_add hS.2 hT.2) (by norm_num)
    _ = 2 * (A + B) *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n := by ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem hp_sub
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n : ℕ} {A B : ℝ}
    {S T : SmoothCcTensor g r s}
    (hS : H2Poly (I := I) (M := M) g P n A S)
    (hT : H2Poly (I := I) (M := M) g P n B T) :
    H2Poly (I := I) (M := M) g P n
      (2 * (A + B)) (S - T) := by
  refine ⟨mul_nonneg (by norm_num) (add_nonneg hS.1 hT.1), ?_⟩
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (S - T) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 S +
          covariantJetNormSq (I := I) (M := M) g 2 T) :=
      covariantJetNormSq_sub_le (I := I) (M := M) g 2 S T
    _ ≤ 2 * (A *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n +
        B * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n) :=
      mul_le_mul_of_nonneg_left (add_le_add hS.2 hT.2) (by norm_num)
    _ = 2 * (A + B) *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n := by ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem hp_smul
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n : ℕ} {A : ℝ} {S : SmoothCcTensor g r s}
    (c : ℝ)
    (hS : H2Poly (I := I) (M := M) g P n A S) :
    H2Poly (I := I) (M := M) g P n
      (c ^ 2 * A) (c • S) := by
  refine ⟨mul_nonneg (sq_nonneg _) hS.1, ?_⟩
  rw [covariantJetNormSq_smul]
  calc
    c ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 S ≤
        c ^ 2 * (A *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n) :=
      mul_le_mul_of_nonneg_left hS.2 (sq_nonneg _)
    _ = c ^ 2 * A *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n := by ring

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_raise
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n m : ℕ} {A : ℝ} {S : SmoothCcTensor g r s}
    (hnm : n ≤ m)
    (hS : H2Poly (I := I) (M := M) g P n A S) :
    H2Poly (I := I) (M := M) g P m A S := by
  have hbase : (1 : ℝ) ≤
      1 + covariantJetNormSq (I := I) (M := M) g 3 P := by
    linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g P]
  refine ⟨hS.1, le_trans hS.2 ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase hnm) hS.1

omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_reindex
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n : ℕ} {A : ℝ} {S : SmoothCcTensor g r s}
    (ρ : Equiv.Perm (Fin r))
    (hS : H2Poly (I := I) (M := M) g P n A S) :
    H2Poly (I := I) (M := M) g P n A
      (reindexCoefficientInputSlots (I := I) (M := M) g r s S ρ) := by
  refine ⟨hS.1, ?_⟩
  rw [covariantJetNormSq_reindexCoefficientInputSlots]
  exact hS.2

omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_slot
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) (k : ℕ)
    {r s n : ℕ} {A : ℝ} {S : SmoothCcTensor g r s}
    (hS : H2Poly g P n A S) :
    H2Poly g P n ((Module.finrank ℝ E : ℝ) ^ k * A)
      (slotExtendIter g r s k S) := by
  have hk : 0 ≤ (Module.finrank ℝ E : ℝ) ^ k := by positivity
  refine ⟨mul_nonneg hk hS.1, ?_⟩
  rw [mul_assoc]
  exact (covariantJetNormSq_slotExtendIter_le g r s k S).trans
    (mul_le_mul_of_nonneg_left hS.2 hk)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_app_of
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {p r c n m : ℕ} {A B : ℝ}
    {Φ : SmoothCcTensor g r c} {W : SmoothCcTensor g p r}
    (C : ℝ) (hC : 0 ≤ C)
    (happ : covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W)
    (hΦ : H2Poly (I := I) (M := M) g P n A Φ)
    (hW : H2Poly (I := I) (M := M) g P m B W) :
    H2Poly (I := I) (M := M) g P (n + m) (C * A * B)
      (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) := by
  let X : ℝ := 1 + covariantJetNormSq (I := I) (M := M) g 3 P
  have hX : 0 ≤ X := by
    dsimp only [X]
    linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g P]
  refine ⟨mul_nonneg (mul_nonneg hC hΦ.1) hW.1, ?_⟩
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 2 W := happ
    _ ≤ C * (A * X ^ n) *
        covariantJetNormSq (I := I) (M := M) g 2 W := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΦ.2 hC)
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W)
    _ ≤ C * (A * X ^ n) * (B * X ^ m) := by
      exact mul_le_mul_of_nonneg_left hW.2
        (mul_nonneg hC (mul_nonneg hΦ.1 (pow_nonneg hX n)))
    _ = (C * A * B) *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ (n + m) := by
      rw [pow_add]
      simp only [X]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciConnectionDifferenceQuadraticTerm_jet_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (Q Qt : ℝ),
        0 ≤ Q → 0 ≤ Qt →
        covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceSection (I := I) g₁ g) ≤ Q →
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciCometricFourTraceCastG0 (I := I) g g₁) ≤ Qt →
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) ≤
          C * Qt * Q ^ 2 := by
  obtain ⟨C, hC, hc⟩ :=
    (ricciConnectionDifferenceQuadraticKernel_jetBounds hDim g (k := 2) (Or.inr rfl)).bound
  obtain ⟨D, hD, hd⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le hDim g 2 4 2
  refine ⟨D * C, mul_nonneg hD hC, ?_⟩
  intro gm Q Qt hQ hQt hconn htrace
  unfold ricciConnectionDifferenceQuadraticTerm
  refine (hd _ _).trans ?_
  have hker := (hc gm).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (covariantJetNormSq_nonneg g _) hconn 2) hC)
  rw [show D * C * Qt * Q ^ 2 = D * Qt * (C * Q ^ 2) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left htrace hD) hker
    (covariantJetNormSq_nonneg g _) (mul_nonneg hD hQt)

private theorem ricciConnectionDifferenceQuadratic_secondOrder_radiusFree_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
  obtain ⟨Kc, hKc, hconn⟩ :=
    conn_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kt, hKt, htrace⟩ :=
    fourtrace_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC, hquad⟩ := ricciConnectionDifferenceQuadraticTerm_jet_bound hDim g
  refine ⟨C * Kt * Kc ^ 2, by positivity, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ
  let X := 1 + covariantJetNormSq g 3 P
  have hX : 0 ≤ X := add_nonneg zero_le_one (covariantJetNormSq_nonneg g _)
  have hc := hconn gm P hP htie hδ_le hδ0 hδ
  have ht := (htrace gm P hP htie hδ_le hδ0 hδ).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (covariantJetNormSq_mono g (by decide : 2 ≤ 3) P) 1) hKt)
  refine (hquad gm (Kc * X) (Kt * X) (mul_nonneg hKc hX)
    (mul_nonneg hKt hX) hc ht).trans_eq ?_
  dsimp only [X]
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem sharp_eq_slot0
    (g g₁ : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc (I := I) g g₁ =
      slotInsertEndoCc (I := I) (M := M) g 0
        (metricComparisonEndomorphismField (I := I) (M := M) g g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g g₁)).toSection x) om =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphism (I := I) g g₁ x) om from rfl]
  rw [cotangentToDual_slotInsertEndoFib (I := I) (M := M) x
    (metricComparisonEndomorphism (I := I) g g₁ x) om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g g₁).toSection x) om =
      g0FlatCLM (I := I) g x (inverseMetricSharpFib (I := I) g₁ x om) from rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [show cotangentToDual (I := I) om
      (metricComparisonEndomorphism (I := I) g g₁ x w) =
      g₁.inner x (inverseMetricSharpFib (I := I) g₁ x om)
        (metricComparisonEndomorphism (I := I) g g₁ x w) from by
    rw [← cotangentToDualLinear_apply]
    exact (inverseMetricSharpFib_inner (I := I) g₁ x om
      (metricComparisonEndomorphism (I := I) g g₁ x w)).symm]
  rw [show metricComparisonEndomorphism (I := I) g g₁ x w =
      inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g x w) from by
    rw [metricComparisonEndomorphism_apply]]
  rw [g₁.symm x (inverseMetricSharpFib (I := I) g₁ x om)
    (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g x w))]
  rw [inverseMetricSharpFib_inner (I := I) g₁ x
    (g0FlatCLM (I := I) g x w) (inverseMetricSharpFib (I := I) g₁ x om)]
  rw [cotangentToDualLinear_apply, cotangentToDual_g0FlatCLM]
  rw [g.symm x w (inverseMetricSharpFib (I := I) g₁ x om)]

private theorem sharp_h3_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 3
          (sharpFlatEndoCc (I := I) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  classical
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Λ, Flow, hΛ, hFlow0, hFlow⟩ :=
    sharpFlatEndoCc_lowOrder_jetL2_radiusFree
      (I := I) (M := M) g
        (2 * Module.finrank ℝ E + 10) hδ₀ hΛ₀0
  refine ⟨Flow 3, hFlow0 3, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    (hFlow g₁ P htie hδ_le hδ0 hδ hsup).2 3 (by omega)

private theorem sharp_h2_low
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  classical
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Λ, Flow, hΛ, hFlow0, hFlow⟩ :=
    sharpFlatEndoCc_lowOrder_jetL2_radiusFree
      (I := I) (M := M) g
        (2 * Module.finrank ℝ E + 10) hδ₀ hΛ₀0
  refine ⟨Flow 2, hFlow0 2, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    (hFlow g₁ P htie hδ_le hδ0 hδ hsup).2 2 (by omega)

private theorem full_slot_h2_low
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g s
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨K₀, hK₀, hsharp⟩ :=
    sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr ^ s * K₀
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hfr s) hK₀
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) ≤
      fr ^ s * covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) := by
      simpa only [fr] using covariantJetNormSq_slotInsertEndoCc_le g s 2
        (metricComparisonEndomorphismField (I := I) (M := M) g g₁)
    _ = fr ^ s * covariantJetNormSq (I := I) (M := M) g 2
        (sharpFlatEndoCc (I := I) g g₁) := by
      rw [sharp_eq_slot0 (I := I) (M := M) g g₁]
    _ ≤ fr ^ s * (K₀ *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left
        (hsharp g₁ P hP htie hδ_le hδ0 hδ) (pow_nonneg hfr s)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring

private theorem connLow_h2_low
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨Ks, hKs, hslot⟩ :=
    full_slot_h2_low (I := I) (M := M) g 2 hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 3 3
  let Kk : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (koszulOperator (I := I) (M := M) g)
  let Kp : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
  let Ki : ℝ := C * Ks * Kk
  let K : ℝ := C * Kp * Ki
  have hKk : 0 ≤ Kk := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hKp : 0 ≤ Kp := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hKi : 0 ≤ Ki := mul_nonneg (mul_nonneg hC hKs) hKk
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC hKp) hKi
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hs :
      H2Poly (I := I) (M := M) g P 0
        (Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 P))
        (slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) := by
    refine ⟨mul_nonneg hKs (by
      linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P]), ?_⟩
    simpa only [H2Poly, pow_zero, mul_one] using
      hslot g₁ P hP htie hδ_le hδ0 hδ
  have hk :
      H2Poly (I := I) (M := M) g P 0 Kk
        (koszulOperator (I := I) (M := M) g) := by
    simpa only [Kk] using hp_const (I := I) (M := M) g P
      (koszulOperator (I := I) (M := M) g)
  have hi := hp_app_of (I := I) (M := M) g P C hC
    (happ _ _) hs hk
  have hp :
      H2Poly (I := I) (M := M) g P 0 Kp
        (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation) := by
    simpa only [Kp] using hp_const (I := I) (M := M) g P
      (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
  have hout := hp_app_of (I := I) (M := M) g P C hC
    (happ _ _) hp hi
  rw [connectionDifferenceLowOrderOperator]
  calc
    _ ≤ C * (Kp * (C *
        (Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) * Kk))) := by
      simpa only [H2Poly, pow_zero, mul_one, Nat.zero_add, mul_assoc]
        using hout.2
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K, Ki]
      ring

private theorem connLower_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) ≤
        (B R * A) ^ 2 := by
  obtain ⟨K, hK, hconn⟩ :=
    connLow_h2_low (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let B : ℝ → ℝ := fun R => Real.sqrt (C * K * (1 + R ^ 2))
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R :=
    fun R _ => Real.sqrt_nonneg _
  refine ⟨B, hB, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) ≤
        K * (1 + R ^ 2) := by
    exact (hconn g₁ P hP htie hδ_le hδ0 hδ).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP2) hK)
  have hgrad :
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 P) ≤ A ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g P).trans hP3
  have hraw := happ
    (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁)
    (covGrad (I := I) (M := M) g 0 2 P)
  have hCKR : 0 ≤ C * K * (1 + R ^ 2) :=
    mul_nonneg (mul_nonneg hC hK) (by positivity)
  have hprod :
      C * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) *
          covariantJetNormSq (I := I) (M := M) g 2
            (covGrad (I := I) (M := M) g 0 2 P) ≤
        (C * K * (1 + R ^ 2)) * A ^ 2 := by
    exact mul_le_mul
      (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hcoeff hC) hgrad
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (covGrad (I := I) (M := M) g 0 2 P))
      (mul_nonneg (mul_nonneg hC hK) (by positivity))
  rw [← connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g g₁ P hP htie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 0 3 3
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁)
          (covGrad (I := I) (M := M) g 0 2 P)) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) *
        covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 P) := hraw
    _ ≤ (C * K * (1 + R ^ 2)) * A ^ 2 := hprod
    _ = (B R * A) ^ 2 := by
      rw [mul_pow, show (B R) ^ 2 = C * K * (1 + R ^ 2) by
        simpa only [B] using Real.sq_sqrt hCKR]

theorem exists_connectionDifferenceSection_jet_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) g₁ g) ≤
        (B R * A) ^ 2 := by
  obtain ⟨B, hB, hlower⟩ :=
    connLower_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨B, hB, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  have heq :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) =
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) g₁ g) := by
    unfold covariantJetNormSq
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection
      (I := I) (M := M) g g₁ i]
  rw [← heq]
  exact hlower g₁ P hP htie hδ_le hδ0 hδ R A hR hA hP2 hP3

theorem exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticKernel g gm) ≤
        (B R * (1 + A) ^ 2) ^ 2 := by
  obtain ⟨C, hC, hc⟩ :=
    (ricciConnectionDifferenceQuadraticKernel_jetBounds hDim g (k := 2) (Or.inr rfl)).bound
  obtain ⟨B, _, hb⟩ :=
    exists_connectionDifferenceSection_jet_two_bound hDim g (δ₀ := 1 / 3)
      (by norm_num) (by norm_num)
  refine ⟨fun R => Real.sqrt C * (B R) ^ 2, fun R _ => by positivity, ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT R A hR hA hT2 hT3
  have hs := hb gm T hT htie hδ_le hδ0 hδT R (1 + A) hR
    (by positivity) hT2 (hT3.trans (pow_le_pow_left₀ hA (by linarith) 2))
  refine (hc gm).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hC, mul_assoc, ← mul_pow]
  rw [mul_pow] at hs
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (covariantJetNormSq_nonneg g _) hs 2) hC

private theorem ricciConnectionDifferenceQuadratic_action_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) W) ≤
        (D R * A ^ 2) ^ 2 := by
  obtain ⟨Bc, hBc, hconn⟩ :=
    exists_connectionDifferenceSection_jet_two_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kt, hKt, htrace⟩ :=
    fourtrace_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Caa, hCaa, haa⟩ :=
    ricciConnectionDifferenceQuadraticTerm_jet_bound (I := I) (M := M) hDim g
  obtain ⟨Capp, hCapp, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  let Z : ℝ → ℝ := fun R =>
    Capp * Caa * (Kt * (1 + R ^ 2)) * (Bc R) ^ 4 * R ^ 2
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R)
  refine ⟨D, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P W hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3 hW2
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hBR : 0 ≤ Bc R := hBc R hR
  have hQt0 : 0 ≤ Kt * (1 + R ^ 2) :=
    mul_nonneg hKt (by positivity)
  have htrace' :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciCometricFourTraceCastG0 (I := I) g g₁) ≤
        Kt * (1 + R ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciCometricFourTraceCastG0 (I := I) g g₁) ≤
        Kt * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
          htrace g₁ P hP htie hδ_le hδ0 hδ
      _ ≤ Kt * (1 + R ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hKt
  have hQ0 : 0 ≤ (Bc R * A) ^ 2 := sq_nonneg _
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm g g₁) ≤
        Caa * (Kt * (1 + R ^ 2)) * ((Bc R * A) ^ 2) ^ 2 :=
    haa g₁ ((Bc R * A) ^ 2) (Kt * (1 + R ^ 2))
      hQ0 hQt0
      (hconn g₁ P hP htie hδ_le hδ0 hδ R A hR hA hP2 hP3)
      htrace'
  have hW20 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 2 W :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have happ' :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) W) ≤
        Capp *
          covariantJetNormSq (I := I) (M := M) g 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) *
          covariantJetNormSq (I := I) (M := M) g 2 W := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (ricciConnectionDifferenceQuadraticTerm g g₁) W
  have hmain :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) W) ≤
        Capp *
            (Caa * (Kt * (1 + R ^ 2)) * ((Bc R * A) ^ 2) ^ 2) *
          R ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) W) ≤
        Capp *
            covariantJetNormSq (I := I) (M := M) g 2
              (ricciConnectionDifferenceQuadraticTerm g g₁) *
          covariantJetNormSq (I := I) (M := M) g 2 W := happ'
      _ ≤ Capp *
            (Caa * (Kt * (1 + R ^ 2)) * ((Bc R * A) ^ 2) ^ 2) *
          covariantJetNormSq (I := I) (M := M) g 2 W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff hCapp) hW20
      _ ≤ Capp *
            (Caa * (Kt * (1 + R ^ 2)) * ((Bc R * A) ^ 2) ^ 2) *
          R ^ 2 := by
        exact mul_le_mul_of_nonneg_left hW2
          (mul_nonneg hCapp
            (mul_nonneg
              (mul_nonneg hCaa hQt0)
              (sq_nonneg _)))
  have hZ0 : 0 ≤ Z R := by
    dsimp only [Z]
    positivity
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciConnectionDifferenceQuadraticTerm g g₁) W) ≤
      Capp *
          (Caa * (Kt * (1 + R ^ 2)) * ((Bc R * A) ^ 2) ^ 2) *
        R ^ 2 := hmain
    _ = Z R * (A ^ 2) ^ 2 := by
      simp only [Z]
      ring
    _ = (D R) ^ 2 * (A ^ 2) ^ 2 := by
      rw [show (D R) ^ 2 = Z R by
        simpa only [D] using Real.sq_sqrt hZ0]
    _ = (D R * A ^ 2) ^ 2 := by ring

private theorem full_slot_h3_rf
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 3
          (slotInsertEndoCc (I := I) (M := M) g s
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨K₀, hK₀, hsharp⟩ :=
    sharp_h3_rf (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr ^ s * K₀
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hfr s) hK₀
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  calc
    covariantJetNormSq (I := I) (M := M) g 3
        (slotInsertEndoCc (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) ≤
      fr ^ s * covariantJetNormSq (I := I) (M := M) g 3
        (slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) := by
      simpa only [fr] using covariantJetNormSq_slotInsertEndoCc_le g s 3
        (metricComparisonEndomorphismField (I := I) (M := M) g g₁)
    _ = fr ^ s * covariantJetNormSq (I := I) (M := M) g 3
        (sharpFlatEndoCc (I := I) g g₁) := by
      rw [sharp_eq_slot0 (I := I) (M := M) g g₁]
    _ ≤ fr ^ s * (K₀ *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P)) :=
      mul_le_mul_of_nonneg_left
        (hsharp g₁ P hP htie hδ_le hδ0 hδ) (pow_nonneg hfr s)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
      simp only [K]
      ring

theorem exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_three_radiusFree_bound
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 3
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨Ks, hKs, hslot⟩ :=
    full_slot_h3_rf (I := I) (M := M) g 2 hδ₀0 hδ₀
  refine ⟨9 / 4 * Ks, mul_nonneg (by norm_num) hKs, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  refine (covariantJetNormSq_connectionDifferenceKernel_le g 3
    (slotInsertEndoCc g 2 (metricComparisonEndomorphismField g g₁))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hslot g₁ P hP htie hδ_le hδ0 hδ) (by norm_num)

theorem exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨Kc, hKc, hconn⟩ :=
    exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_three_radiusFree_bound g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 4
  let Kp : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  let K : ℝ := C * Kp * Kc
  have hKp : 0 ≤ Kp := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC hKp) hKc
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hp :
      H2Poly (I := I) (M := M) g P 0 Kp
        (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation) := by
    simpa only [Kp] using hp_const (I := I) (M := M) g P
      (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  have hg :
      H2Poly (I := I) (M := M) g P 1 Kc
        (covGrad (I := I) (M := M) g 3 3
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁)) := by
    refine ⟨hKc, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 3 3
            (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁)) ≤
        covariantJetNormSq (I := I) (M := M) g 3
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) :=
        covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g _
      _ ≤ Kc * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        hconn g₁ P hP htie hδ_le hδ0 hδ
      _ = Kc * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hout :=
    hp_app_of (I := I) (M := M) g P C hC (happ _ _) hp hg
  simpa only [K, ricciConnectionDerivativeCoefficient, Nat.zero_add, H2Poly, pow_one] using hout.2

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem gradP_hp
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    H2Poly (I := I) (M := M) g P 1 1
      (covGrad (I := I) (M := M) g 0 2 P) := by
  refine ⟨by norm_num, ?_⟩
  rw [one_mul, pow_one]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (covGrad (I := I) (M := M) g 0 2 P) ≤
      covariantJetNormSq (I := I) (M := M) g 3 P :=
      covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g P
    _ ≤ 1 + covariantJetNormSq (I := I) (M := M) g 3 P := by linarith

private theorem dagAct_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁)
            (covGrad (I := I) (M := M) g 0 2 P)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 2 := by
  obtain ⟨Kd, hKd, hdag⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  let K : ℝ := C * Kd
  have hK : 0 ≤ K := mul_nonneg hC hKd
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hd :
      H2Poly (I := I) (M := M) g P 1 Kd
        (ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁) := by
    refine ⟨hKd, ?_⟩
    simpa only [H2Poly, pow_one] using
      hdag g₁ P hP htie hδ_le hδ0 hδ
  have hPgrad := gradP_hp (I := I) (M := M) g P
  have hout :=
    hp_app_of (I := I) (M := M) g P C hC (happ _ _) hd hPgrad
  simpa only [K, mul_one, Nat.reduceAdd, H2Poly] using hout.2

omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_domperm
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {s n : ℕ} {A : ℝ} {S : SmoothCcTensor g 0 s}
    (σ : Equiv.Perm (Fin s))
    (hS : H2Poly (I := I) (M := M) g P n A S) :
    H2Poly (I := I) (M := M) g P n A
      (domDomCongrSection (I := I) g σ S) := by
  refine ⟨hS.1, ?_⟩
  rw [covariantJetNormSq_domDomCongrSection]
  exact hS.2

omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_rsperm
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n : ℕ} {A : ℝ} {S : SmoothCcTensor g r s}
    (σ : Equiv.Perm (Fin s))
    (hS : H2Poly (I := I) (M := M) g P n A S) :
    H2Poly (I := I) (M := M) g P n A
      (rsDomDomCongrSection (I := I) (M := M) g r s σ S) := by
  refine ⟨hS.1, ?_⟩
  rw [covariantJetNormSq_rsDomDomCongrSection]
  exact hS.2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma zeroRank_decomp (x : M) (t : Tensor0SSpace 0 I x) :
    t = (Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0)) •
      unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [show m = (fun i : Fin 0 => i.elim0 : Fin 0 → E) from by
    funext k
    exact k.elim0]
  rw [Tensor0SSpace.toModel_smul, smul_apply]
  rw [show Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x)
      (fun i : Fin 0 => i.elim0) = 1 from by
    rw [unitTensor, Tensor0SSpace.toModel_ofModel]
    rfl]
  rw [smul_eq_mul, mul_one]

private theorem curvMono_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (S : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4)),
        covariantJetNormSq (I := I) (M := M) g 2
            (curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g₁
              (ccTensorUnitValueSection (I := I) (M := M) g S)
              (ccTensorUnitValueSection_contMDiff
                (I := I) (M := M) g S) σ) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2
              (cometricDoublePairTraceCoefficient g g₁) *
            covariantJetNormSq (I := I) (M := M) g 2 S := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 4 6 2
  let fr : ℝ := Module.finrank ℝ E
  let C : ℝ := Ca * fr ^ 4
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨C, mul_nonneg hCa (pow_nonneg hfr 4), ?_⟩
  intro g₁ S σ
  dsimp only [curvatureDecompositionMonomialCoeffField]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialCoeffField_eq_pairTrace (I := I) (M := M) g g₁ S σ]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 4 6 2
          (cometricDoublePairTraceCoefficient g g₁)
          (rsDomDomCongrSection (I := I) (M := M) g 4 6
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation σ)
            (slotExtendIter (I := I) (M := M) g 0 2 4 S))) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g g₁) *
        covariantJetNormSq (I := I) (M := M) g 2
          (rsDomDomCongrSection (I := I) (M := M) g 4 6
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation σ)
            (slotExtendIter (I := I) (M := M) g 0 2 4 S)) :=
      happ _ _
    _ = Ca * covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g g₁) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotExtendIter (I := I) (M := M) g 0 2 4 S) := by
      rw [covariantJetNormSq_rsDomDomCongrSection]
    _ ≤ Ca * covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g g₁) *
        (fr ^ 4 * covariantJetNormSq (I := I) (M := M) g 2 S) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtendIter_le g 0 2 4 S)
        (mul_nonneg hCa
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _))
    _ = C * covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g g₁) *
        covariantJetNormSq (I := I) (M := M) g 2 S := by
      simp only [C, fr]
      ring

private theorem ricciCovariantDerivativeConnectionDifference_secondOrder_radiusFree_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
  obtain ⟨Kg, hKg, hG⟩ :=
    dagAct_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ke, hKe, hE⟩ :=
    full_slot_h3_rf (I := I) (M := M) g 1 hδ₀0 hδ₀
  obtain ⟨Cr, hCr, href⟩ :=
    exists_decompositionKernelContractionMonomialField_covariantJetNormSq_le
      (I := I) (M := M) g g 2
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Km : ℝ := Ca * (Cr * Kg) * Ke
  let K : ℝ := 2 * (Km + Km)
  have hKm : 0 ≤ Km :=
    mul_nonneg (mul_nonneg hCa (mul_nonneg hCr hKg)) hKe
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg hKm hKm)
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  let G : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁)
      (covGrad (I := I) (M := M) g 0 2 P)
  let Eop : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g g₁)
  have hGp :
      H2Poly (I := I) (M := M) g P 2 Kg G := by
    refine ⟨hKg, ?_⟩
    simpa only [G, H2Poly] using
      hG g₁ P hP htie hδ_le hδ0 hδ
  have hEp :
      H2Poly (I := I) (M := M) g P 1 Ke Eop := by
    refine ⟨hKe, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Eop ≤
        covariantJetNormSq (I := I) (M := M) g 3 Eop :=
        covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) Eop
      _ ≤ Ke * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        hE g₁ P hP htie hδ_le hδ0 hδ
      _ = Ke * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hRp (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 2 (Cr * Kg)
        (decompositionKernelContractionMonomialField
          (I := I) (M := M) g g G σ) := by
    refine ⟨mul_nonneg hCr hKg, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (decompositionKernelContractionMonomialField
            (I := I) (M := M) g g G σ) ≤
        Cr * covariantJetNormSq (I := I) (M := M) g 2 G :=
        href G σ
      _ ≤ Cr * (Kg *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 2) :=
        mul_le_mul_of_nonneg_left hGp.2 hCr
      _ = (Cr * Kg) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 2 := by ring
  have hmono (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 3 Km
        (ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g g₁ G σ) := by
    simpa only [Km, ricciConnectionDifferenceDerivativeContractionMonomial, Nat.reduceAdd] using
      hp_app_of (I := I) (M := M) g P Ca hCa (happ _ _)
        (hRp σ) hEp
  have hsub :=
    hp_sub (I := I) (M := M) g P
      (hmono ricciConnectionDifferenceDerivativeCyclicPermutation) (hmono ricciConnectionDifferenceDerivativeFirstPairSwap)
  simpa only [K, ricciCovariantDerivativeConnectionDifferenceLowOrder, ricciConnectionDifferenceDerivativeContraction, G, Nat.reduceAdd, H2Poly] using hsub.2

private theorem ricciCovariantDerivativeConnectionDifference_action_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Kd, hKd, hdag⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Cg, hCg, happG⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨Cr, hCr, href⟩ :=
    exists_decompositionKernelContractionMonomialField_covariantJetNormSq_le
      (I := I) (M := M) g g 2
  obtain ⟨Ke, hKe, hendo⟩ :=
    full_slot_h2_low (I := I) (M := M) g 1 hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  obtain ⟨Co, hCo, happO⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  let B : ℝ → ℝ := fun R =>
    Co * (4 * Ca * Cr * Cg * Kd * Ke * (1 + R ^ 2)) * R ^ 2
  let D : ℝ → ℝ := fun R => Real.sqrt (B R)
  refine ⟨D, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P W hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3 hW2
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hX0 : 0 ≤ 1 + R ^ 2 := by positivity
  have hDag :
      H2Poly (I := I) (M := M) g P 0 (Kd * (1 + A ^ 2))
        (ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁) := by
    refine ⟨mul_nonneg hKd (by positivity), ?_⟩
    simpa only [H2Poly, pow_zero, mul_one] using
      (hdag g₁ P hP htie hδ_le hδ0 hδ).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hKd)
  have hGrad :
      H2Poly (I := I) (M := M) g P 0 (A ^ 2)
        (covGrad (I := I) (M := M) g 0 2 P) := by
    refine ⟨hA2, ?_⟩
    simpa only [H2Poly, pow_zero, mul_one] using
      (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g P).trans hP3
  let G : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁)
      (covGrad (I := I) (M := M) g 0 2 P)
  have hG :
      H2Poly (I := I) (M := M) g P 0
        (Cg * (Kd * (1 + A ^ 2)) * A ^ 2) G := by
    simpa only [G, Nat.zero_add] using
      hp_app_of (I := I) (M := M) g P Cg hCg
        (happG _ _) hDag hGrad
  have hRef (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 0
        (Cr * (Cg * (Kd * (1 + A ^ 2)) * A ^ 2))
        (decompositionKernelContractionMonomialField
          (I := I) (M := M) g g G σ) := by
    refine ⟨mul_nonneg hCr hG.1, ?_⟩
    simpa only [H2Poly, pow_zero, mul_one] using
      (href G σ).trans
        (mul_le_mul_of_nonneg_left hG.2 hCr)
  let Eop : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g g₁)
  have hE :
      H2Poly (I := I) (M := M) g P 0
        (Ke * (1 + R ^ 2)) Eop := by
    refine ⟨mul_nonneg hKe hX0, ?_⟩
    simpa only [H2Poly, pow_zero, mul_one, Eop] using
      (hendo g₁ P hP htie hδ_le hδ0 hδ).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP2) hKe)
  have hMono (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 0
        (Ca *
          (Cr * (Cg * (Kd * (1 + A ^ 2)) * A ^ 2)) *
          (Ke * (1 + R ^ 2)))
        (ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g g₁ G σ) := by
    simpa only [ricciConnectionDifferenceDerivativeContractionMonomial, Eop, Nat.zero_add] using
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happA _ _) (hRef σ) hE
  have hDA :
      H2Poly (I := I) (M := M) g P 0
        (2 * (
          Ca * (Cr * (Cg * (Kd * (1 + A ^ 2)) * A ^ 2)) *
              (Ke * (1 + R ^ 2)) +
            Ca * (Cr * (Cg * (Kd * (1 + A ^ 2)) * A ^ 2)) *
              (Ke * (1 + R ^ 2))))
        (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) := by
    simpa only [ricciCovariantDerivativeConnectionDifferenceLowOrder, ricciConnectionDifferenceDerivativeContraction, G] using
      hp_sub (I := I) (M := M) g P
        (hMono ricciConnectionDifferenceDerivativeCyclicPermutation) (hMono ricciConnectionDifferenceDerivativeFirstPairSwap)
  have hPass :
      H2Poly (I := I) (M := M) g P 0 (R ^ 2) W := by
    exact ⟨hR2, by
      simpa only [H2Poly, pow_zero, mul_one] using hW2⟩
  have hOut :=
    hp_app_of (I := I) (M := M) g P Co hCo
      (happO (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W)
      hDA hPass
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W) ≤
        B R * (1 + A ^ 2) * A ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W) ≤
        Co *
          (2 * (
            Ca * (Cr * (Cg * (Kd * (1 + A ^ 2)) * A ^ 2)) *
                (Ke * (1 + R ^ 2)) +
              Ca * (Cr * (Cg * (Kd * (1 + A ^ 2)) * A ^ 2)) *
                (Ke * (1 + R ^ 2)))) *
          R ^ 2 := by
            simpa only [H2Poly, pow_zero, mul_one,
              operatorFieldComposition_zero_eq_operatorFieldApply, Nat.zero_add] using hOut.2
      _ = B R * (1 + A ^ 2) * A ^ 2 := by
        simp only [B]
        ring
  have hB0 : 0 ≤ B R := by
    dsimp only [B]
    positivity
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W) ≤
      B R * (1 + A ^ 2) * A ^ 2 := hraw
    _ ≤ B R * (A + A ^ 2) ^ 2 := by
      have hscalar : (1 + A ^ 2) * A ^ 2 ≤ (A + A ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg A, mul_nonneg hA (sq_nonneg A)]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hscalar hB0
    _ = (D R * (A + A ^ 2)) ^ 2 := by
      rw [mul_pow, show (D R) ^ 2 = B R by
        simpa only [D] using Real.sq_sqrt hB0]

private theorem ricciGood_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_hW : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g W x u v =
            ccTensorBilin (I := I) g W x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g g₁ P) W) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Daa, hDaa, haa⟩ :=
    ricciConnectionDifferenceQuadratic_action_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Dda, hDda, hda⟩ :=
    ricciCovariantDerivativeConnectionDifference_action_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let Z : ℝ → ℝ := fun R => 2 * ((Daa R) ^ 2 + (Dda R) ^ 2)
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R)
  refine ⟨D, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P W hP hW htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3 hW2
  have hAA := haa g₁ P W hP htie hδ_le hδ0 hδ
    R A hR hA hP2 hP3 hW2
  have hDA := hda g₁ P W hP htie hδ_le hδ0 hδ
    R A hR hA hP2 hP3 hW2
  have hAB : A ^ 2 ≤ A + A ^ 2 := by linarith
  have hAAmono :
      (Daa R * A ^ 2) ^ 2 ≤
        (Daa R * (A + A ^ 2)) ^ 2 := by
    exact pow_le_pow_left₀
      (mul_nonneg (hDaa R hR) (sq_nonneg A))
      (mul_le_mul_of_nonneg_left hAB (hDaa R hR)) 2
  have hZ0 : 0 ≤ Z R := by
    dsimp only [Z]
    positivity
  rw [symmetrizedRicciConnectionDifferenceLowOrderCoefficient,
    ccInputSlotSymm_apply_of_symmetric (I := I) (M := M) g _ W hW,
    ricciConnectionDifferenceLowOrderCoefficient, operatorFieldApplication_add_left]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciConnectionDifferenceQuadraticTerm g g₁) W +
          operatorFieldApply (I := I) (M := M) g 2 2
            (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W) ≤
      2 * (
        covariantJetNormSq (I := I) (M := M) g 2
            (operatorFieldApply (I := I) (M := M) g 2 2
              (ricciConnectionDifferenceQuadraticTerm g g₁) W) +
          covariantJetNormSq (I := I) (M := M) g 2
            (operatorFieldApply (I := I) (M := M) g 2 2
              (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) W)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((Daa R * A ^ 2) ^ 2 +
        (Dda R * (A + A ^ 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hAA hDA) (by norm_num)
    _ ≤ 2 * ((Daa R * (A + A ^ 2)) ^ 2 +
        (Dda R * (A + A ^ 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hAAmono le_rfl) (by norm_num)
    _ = Z R * (A + A ^ 2) ^ 2 := by
      simp only [Z]
      ring
    _ = (D R * (A + A ^ 2)) ^ 2 := by
      rw [mul_pow, show (D R) ^ 2 = Z R by
        simpa only [D] using Real.sq_sqrt hZ0]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem inputSymm_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ C : SmoothCcTensor g 2 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (ccInputSlotSymm (I := I) (M := M) g C) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 C := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Ks : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (ccSlotSwapField (I := I) (M := M) g)
  let K : ℝ := 2 * (1 + Ca * Ks)
  have hKs : 0 ≤ Ks := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg (by norm_num) (mul_nonneg hCa hKs))
  refine ⟨K, hK, ?_⟩
  intro C
  have hC0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C
  have happ' :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 C * Ks := by
        simpa only [Ks] using happ C
          (ccSlotSwapField (I := I) (M := M) g)
      _ = (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by ring
  unfold ccInputSlotSymm
  rw [covariantJetNormSq_smul]
  have hsum0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
      (ccSlotSwapField (I := I) (M := M) g))
  calc
    ((1 : ℝ) / 2) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
      covariantJetNormSq (I := I) (M := M) g 2
        (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
          (ccSlotSwapField (I := I) (M := M) g)) := by
      nlinarith only [hsum0]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 C +
        covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g))) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 C _
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 C +
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl happ') (by norm_num)
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 C := by
      simp only [K]
      ring

private theorem ricciGood_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g g₁ P) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
  obtain ⟨Kaa, hKaa, haa⟩ :=
    ricciConnectionDifferenceQuadratic_secondOrder_radiusFree_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kda, hKda, hda⟩ :=
    ricciCovariantDerivativeConnectionDifference_secondOrder_radiusFree_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Cs, hCs, hsymm⟩ :=
    inputSymm_h2 (I := I) (M := M) hDim g
  let Kl : ℝ := 2 * (Kaa + Kda)
  let K : ℝ := Cs * Kl
  have hKl : 0 ≤ Kl :=
    mul_nonneg (by norm_num) (add_nonneg hKaa hKda)
  have hK : 0 ≤ K := mul_nonneg hCs hKl
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hAA :
      H2Poly (I := I) (M := M) g P 3 Kaa
        (ricciConnectionDifferenceQuadraticTerm g g₁) :=
    ⟨hKaa, haa g₁ P hP htie hδ_le hδ0 hδ⟩
  have hDA :
      H2Poly (I := I) (M := M) g P 3 Kda
        (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g g₁ P) :=
    ⟨hKda, hda g₁ P hP htie hδ_le hδ0 hδ⟩
  have hlow :
      H2Poly (I := I) (M := M) g P 3 Kl
        (ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g g₁ P) := by
    simpa only [Kl, ricciConnectionDifferenceLowOrderCoefficient] using
      hp_add (I := I) (M := M) g P hAA hDA
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g g₁ P) =
      covariantJetNormSq (I := I) (M := M) g 2
        (ccInputSlotSymm (I := I) (M := M) g
          (ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g g₁ P)) := rfl
    _ ≤ Cs * covariantJetNormSq (I := I) (M := M) g 2
        (ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g g₁ P) :=
      hsymm _
    _ ≤ Cs * (Kl *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3) :=
      mul_le_mul_of_nonneg_left hlow.2 hCs
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
      simp only [K]
      ring

private theorem cometric_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 1) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  classical
  let aStar : ℕ := 2 * Module.finrank ℝ E + 10
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Λ, F, hΛ, hF, hcast⟩ :=
    cometricCastG0_order0sup_jetL2_radiusFree
      (I := I) (M := M) g aStar hδ₀ hΛ₀0
  refine ⟨F 2, hF 2, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  have hraw := (hcast g₁ P htie hδ_le hδ0 hδ hsup).2 2 (by
    dsimp only [aStar]
    omega)
  have h23 := covariantJetNormSq_mono (I := I) (M := M) g
    (by omega : 2 ≤ 3) P
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (pureTrace g g₁ 1) ≤
      F 2 * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hraw
    _ ≤ F 2 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h23) (hF 2)

private theorem exists_cometricCastG0_covariantJetNormSq_two_low_bound
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 1) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  classical
  let aStar : ℕ := 2 * Module.finrank ℝ E + 10
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Λ, F, hΛ, hF, hcast⟩ :=
    cometricCastG0_order0sup_jetL2_radiusFree
      (I := I) (M := M) g aStar hδ₀ hΛ₀0
  refine ⟨F 2, hF 2, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  have hraw := (hcast g₁ P htie hδ_le hδ0 hδ hsup).2 2 (by
    dsimp only [aStar]
    omega)
  simpa only [covariantJetNormSq, Nat.reduceAdd] using hraw

private theorem exists_reindexedCometricDoubleTrace_covariantJetNormSq_two_low_bound
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  obtain ⟨Kc, hKc, hc⟩ :=
    exists_cometricCastG0_covariantJetNormSq_two_low_bound (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr * Kc
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg hfr hKc
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)‖ ^ 2 ≤
      ∑ i ∈ Finset.range 3, fr *
        ‖iteratedCovGrad (I := I) g 3 1 i
          (pureTrace g g₁ 1)‖ ^ 2 := by
        exact Finset.sum_le_sum fun i _ => by
          simpa only [fr] using
            norm_iteratedCovGrad_reindexedCometricDoubleTrace_sq_le (I := I) (M := M) g g₁ i
    _ = fr * covariantJetNormSq (I := I) (M := M) g 2
        (pureTrace g g₁ 1) := by
      rw [← Finset.mul_sum]
    _ ≤ fr * (Kc *
        (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left
        (hc g₁ P hP htie hδ_le hδ0 hδ) hfr
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring

private theorem riemLive_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨Kc, hKc, hc⟩ :=
    cometric_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr * Kc
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg hfr hKc
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)‖ ^ 2 ≤
      ∑ i ∈ Finset.range 3, fr *
        ‖iteratedCovGrad (I := I) g 3 1 i
          (pureTrace g g₁ 1)‖ ^ 2 := by
        exact Finset.sum_le_sum fun i _ => by
          simpa only [fr] using
            norm_iteratedCovGrad_reindexedCometricDoubleTrace_sq_le (I := I) (M := M) g g₁ i
    _ = fr * covariantJetNormSq (I := I) (M := M) g 2
        (pureTrace g g₁ 1) := by
      rw [← Finset.mul_sum]
    _ ≤ fr * (Kc *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P)) :=
      mul_le_mul_of_nonneg_left
        (hc g₁ P hP htie hδ_le hδ0 hδ) hfr
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
      simp only [K]
      ring

private theorem lieCorrectionZeroRiem_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨Kl, hKl, hlive⟩ :=
    riemLive_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let B : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (lieCorrectionZeroRiemannLift (I := I) g)
  let K : ℝ := Ca * Kl * B
  have hB : 0 ≤ B :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
      (lieCorrectionZeroRiemannLift (I := I) g)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hCa hKl) hB
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hLive := hlive g₁ P hP htie hδ_le hδ0 hδ
  have hApp := happ
    (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)
    (lieCorrectionZeroRiemannLift (I := I) g)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) =
      covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)
          (lieCorrectionZeroRiemannLift (I := I) g)) := by
        rw [lieCorrectionZeroRiemann_eq_ccOperatorFieldComp (I := I) (M := M) g g₁]
        unfold covariantJetNormSq
        apply Finset.sum_congr rfl
        intro q _
        rw [iteratedCovGrad_neg, norm_neg]
    _ ≤ Ca *
        covariantJetNormSq (I := I) (M := M) g 2
          (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) *
        covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemannLift (I := I) g) := hApp
    _ ≤ Ca * (Kl *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P)) * B := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLive hCa) hB
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
      simp only [K]
      ring

private theorem lieCorrectionZeroRiem_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) W) ≤
        (D * (A + A ^ 2)) ^ 2 := by
  obtain ⟨K, hK, hcoeff⟩ :=
    lieCorrectionZeroRiem_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  let Z : ℝ := C * K
  let D : ℝ := Real.sqrt Z
  have hZ : 0 ≤ Z := mul_nonneg hC hK
  refine ⟨D, Real.sqrt_nonneg _, ?_⟩
  intro g₁ P W hP htie δ hδ_le hδ0 hδ A hA hP3 hW2
  have hcoeff' :
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) ≤
        K * (1 + A ^ 2) := by
    exact (hcoeff g₁ P hP htie hδ_le hδ0 hδ).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hK)
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) W) ≤
        Z * (1 + A ^ 2) * A ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) W) ≤
        C * covariantJetNormSq (I := I) (M := M) g 2
            (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) *
          covariantJetNormSq (I := I) (M := M) g 2 W := by
            simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
              happ (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) W
      _ ≤ C * (K * (1 + A ^ 2)) * A ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hcoeff' hC) hW2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W)
          (mul_nonneg hC (mul_nonneg hK (by positivity)))
      _ = Z * (1 + A ^ 2) * A ^ 2 := by
        simp only [Z]
        ring
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g g₁) W) ≤
      Z * (1 + A ^ 2) * A ^ 2 := hraw
    _ ≤ Z * (A + A ^ 2) ^ 2 := by
      have hscalar : (1 + A ^ 2) * A ^ 2 ≤ (A + A ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg A, mul_nonneg hA (sq_nonneg A)]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hscalar hZ
    _ = (D * (A + A ^ 2)) ^ 2 := by
      rw [mul_pow, show D ^ 2 = Z by
        simpa only [D] using Real.sq_sqrt hZ]

private theorem mcd_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  classical
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀ : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨F, hF, hmcd⟩ :=
    metricConnectionDifferenceLoweredCoefficient_l2_radius_free (I := I) (M := M) g g hδ₀ hΛ₀
  let K : ℝ := ∑ q ∈ Finset.range 3, F q
  have hK : 0 ≤ K := by
    exact Finset.sum_nonneg fun q _ => hF q
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  unfold covariantJetNormSq
  calc
    ∑ q ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 3 q
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)‖ ^ 2 ≤
      ∑ q ∈ Finset.range 3,
        F q * (1 + ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hraw := hmcd g₁ P htie hδ_le hδ0 hδ hsup q
        have hsub : Finset.range (q + 2) ⊆ Finset.range 4 :=
          Finset.range_subset_range.mpr (by
            have : q < 3 := Finset.mem_range.mp hq
            omega)
        have hsum :
            (∑ j ∈ Finset.range (q + 2),
                ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤
              ∑ j ∈ Finset.range 4,
                ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => sq_nonneg
              ‖iteratedCovGrad (I := I) g 0 2 j P‖)
        exact le_trans hraw
          (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl hsum) (hF q))
    _ = K * (1 + ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) := by
      rw [← Finset.sum_mul]

private theorem mcd_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) ≤
        (B R * A) ^ 2 := by
  obtain ⟨Bc, hBc, hconn⟩ :=
    connLower_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Cc, hCc, hcorr⟩ :=
    metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  let Z : ℝ → ℝ := fun R =>
    2 * (1 + Cc * R ^ 2) * (Bc R) ^ 2
  let B : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hZ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (add_nonneg (by norm_num) (mul_nonneg hCc (sq_nonneg R))))
      (sq_nonneg (Bc R))
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  let X : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifference (I := I) (M := M) g g₁ g
  let Y : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g g₁ g P
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        (Bc R * A) ^ 2 := by
    rw [show X = metricLoweredConnectionDifferenceCoefficient (I := I) g g₁ from by
      simp only [X, metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc]]
    exact hconn g₁ P hP htie hδ_le hδ0 hδ
      R A hR hA hP2 hP3
  have hYraw :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Cc * covariantJetNormSq (I := I) (M := M) g 2 P *
          covariantJetNormSq (I := I) (M := M) g 2 X := by
    simpa only [covariantJetNormSq, X, Y] using hcorr g₁ g P
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Cc * R ^ 2 * (Bc R * A) ^ 2 := by
    exact hYraw.trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hP2 hCc) hX
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X)
        (mul_nonneg hCc (sq_nonneg R)))
  have hadd := covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y
  rw [metricConnectionDifferenceLoweredCoefficient_eq_lowered_add_correction (I := I) (M := M) g g₁ g P htie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) := hadd
    _ ≤ 2 * ((Bc R * A) ^ 2 +
        Cc * R ^ 2 * (Bc R * A) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ = Z R * A ^ 2 := by
      simp only [Z]
      ring
    _ = (B R * A) ^ 2 := by
      rw [mul_pow, show (B R) ^ 2 = Z R by
        simpa only [B] using Real.sq_sqrt (hZ R hR)]

private theorem connLower_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 2 := by
  obtain ⟨Ko, hKo, hop⟩ :=
    exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_three_radiusFree_bound g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let K : ℝ := Ca * Ko
  have hK : 0 ≤ K := mul_nonneg hCa hKo
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hOp : H2Poly (I := I) (M := M) g P 1 Ko
      (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) := by
    refine ⟨hKo, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) ≤
        covariantJetNormSq (I := I) (M := M) g 3
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) :=
            covariantJetNormSq_mono (I := I) (M := M) g (by omega) _
      _ ≤ Ko * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        hop g₁ P hP htie hδ_le hδ0 hδ
      _ = Ko * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hGrad : H2Poly (I := I) (M := M) g P 1 1
      (covGrad (I := I) (M := M) g 0 2 P) := by
    refine ⟨by norm_num, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g 0 2 P) ≤
        covariantJetNormSq (I := I) (M := M) g 3 P :=
          covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g P
      _ ≤ 1 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        simp only [one_mul, pow_one]
        linarith
  have hApp :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happ (connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁)
        (covGrad (I := I) (M := M) g 0 2 P))
      hOp hGrad
  rw [← connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g g₁ P hP htie]
  simpa only [K, Nat.reduceAdd, mul_one] using hApp.2

private theorem wOmega_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
  obtain ⟨Kt, hKt, htrace⟩ :=
    trace_h2_rf (I := I) (M := M) 1 g hδ₀0 hδ₀
  obtain ⟨Kc, hKc, hconn⟩ :=
    connLower_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  let K : ℝ := Ca * Kt * Kc
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hCa hKt) hKc
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hTr : H2Poly (I := I) (M := M) g P 1 Kt
      (reindexedPureTrace g g₁ 1 (Equiv.refl _)) := by
    refine ⟨hKt, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ 1 (Equiv.refl _)) ≤
        Kt * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
          htrace g₁ P hP htie hδ_le hδ0 hδ _
      _ ≤ Kt * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) P))
          hKt
      _ = Kt * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hConn : H2Poly (I := I) (M := M) g P 2 Kc
      (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) :=
    ⟨hKc, hconn g₁ P hP htie hδ_le hδ0 hδ⟩
  have hApp :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happ
        (reindexedPureTrace g g₁ 1 (Equiv.refl _))
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁))
      hTr hConn
  rw [deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g g₁]
  simpa only [K, Nat.reduceAdd] using hApp.2

private theorem wOmega_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g) ≤
        (B R * A) ^ 2 := by
  obtain ⟨Kt, hKt, htrace⟩ :=
    trace_h2_rf (I := I) (M := M) 1 g hδ₀0 hδ₀
  obtain ⟨Bc, hBc, hconn⟩ :=
    connLower_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  let Z : ℝ → ℝ := fun R =>
    Ca * (Kt * (1 + R ^ 2)) * (Bc R) ^ 2
  let B : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hZ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg hCa (mul_nonneg hKt (by positivity)))
      (sq_nonneg (Bc R))
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  have hTr :
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ 1 (Equiv.refl _)) ≤
        Kt * (1 + R ^ 2) :=
    (htrace g₁ P hP htie hδ_le hδ0 hδ _).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hP2) hKt)
  have hConn :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) ≤
        (Bc R * A) ^ 2 :=
    hconn g₁ P hP htie hδ_le hδ0 hδ
      R A hR hA hP2 hP3
  have hApp := happ
    (reindexedPureTrace g g₁ 1 (Equiv.refl _))
    (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁)
  rw [deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g g₁]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 0 3 1
          (reindexedPureTrace g g₁ 1 (Equiv.refl _))
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁)) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ 1 (Equiv.refl _)) *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) := hApp
    _ ≤ Ca * (Kt * (1 + R ^ 2)) * (Bc R * A) ^ 2 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hTr hCa) hConn
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁))
        (mul_nonneg hCa (mul_nonneg hKt (by positivity)))
    _ = Z R * A ^ 2 := by
      simp only [Z]
      ring
    _ = (B R * A) ^ 2 := by
      rw [mul_pow, show (B R) ^ 2 = Z R by
        simpa only [B] using Real.sq_sqrt (hZ R hR)]

private theorem ip_h2
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ om : SmoothCcTensor g 0 1,
        covariantJetNormSq (I := I) (M := M) g 2
            (ipLowCc (I := I) (M := M) g om) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 om := by
  obtain ⟨c, hc0, hc⟩ :=
    norm_iteratedCovGrad_ipLow_le (I := I) (M := M) g
  let C : ℝ := ∑ l ∈ Finset.range 3, c l
  have hC : 0 ≤ C := Finset.sum_nonneg fun l _ => hc0 l
  refine ⟨C, hC, ?_⟩
  intro om
  unfold covariantJetNormSq
  calc
    ∑ l ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 2 1 l
          (ipLowCc (I := I) (M := M) g om)‖ ^ 2 ≤
      ∑ l ∈ Finset.range 3, c l *
        (∑ m ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 1 m om‖ ^ 2) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hraw := hc om l
        have hsub : Finset.range (l + 1) ⊆ Finset.range 3 :=
          Finset.range_subset_range.mpr (by
            have : l < 3 := Finset.mem_range.mp hl
            omega)
        have hsum :
            (∑ m ∈ Finset.range (l + 1),
                ‖iteratedCovGrad (I := I) g 0 1 m om‖ ^ 2) ≤
              ∑ m ∈ Finset.range 3,
                ‖iteratedCovGrad (I := I) g 0 1 m om‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun m _ _ => sq_nonneg
              ‖iteratedCovGrad (I := I) g 0 1 m om‖)
        exact le_trans hraw
          (mul_le_mul_of_nonneg_left hsum (hc0 l))
    _ = C * ∑ m ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 1 m om‖ ^ 2 := by
      rw [← Finset.sum_mul]

omit [NeZero (Module.finrank ℝ E)] in
private theorem vbMcd_h2
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g₁ : SmoothRiemannianMetric I M,
        covariantJetNormSq (I := I) (M := M) g 2
            (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) := by
  let C : ℝ := Module.finrank ℝ E
  have hC : 0 ≤ C := Nat.cast_nonneg _
  refine ⟨C, hC, ?_⟩
  intro g₁
  unfold covariantJetNormSq
  calc
    ∑ m ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 1 4 m
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁)‖ ^ 2 ≤
      ∑ m ∈ Finset.range 3, C *
        ‖iteratedCovGrad (I := I) g 0 3 m
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)‖ ^ 2 := by
        exact Finset.sum_le_sum fun m _ => by
          simpa only [C] using
            norm_iteratedCovGrad_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sq_le (I := I) (M := M) g g₁ m
    _ = C * ∑ m ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 3 m
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)‖ ^ 2 := by
      rw [← Finset.mul_sum]

private theorem lieCorrectionZeroVB_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundle (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 5 := by
  obtain ⟨Kl, hKl, hlive⟩ :=
    riemLive_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Km, hKm, hmcd⟩ :=
    mcd_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ko, hKo, homega⟩ :=
    wOmega_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Cv, hCv, hvb⟩ := vbMcd_h2 (I := I) (M := M) g
  obtain ⟨Ci, hCi, hip⟩ := ip_h2 (I := I) (M := M) g
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 1 4
  obtain ⟨Cb, hCb, happB⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let Kvm : ℝ := Cv * Km
  let Kip : ℝ := Ci * Ko
  let Kinner : ℝ := Ca * Kvm * Kip
  let Kouter : ℝ := Cb * Kl * Kinner
  let K : ℝ := (2 : ℝ) ^ 2 * Kouter
  have hKvm : 0 ≤ Kvm := mul_nonneg hCv hKm
  have hKip : 0 ≤ Kip := mul_nonneg hCi hKo
  have hKinner : 0 ≤ Kinner :=
    mul_nonneg (mul_nonneg hCa hKvm) hKip
  have hKouter : 0 ≤ Kouter :=
    mul_nonneg (mul_nonneg hCb hKl) hKinner
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hKouter
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hLive : H2Poly (I := I) (M := M) g P 1 Kl
      (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) :=
    ⟨hKl, by
      simpa only [pow_one] using
        hlive g₁ P hP htie hδ_le hδ0 hδ⟩
  have hMcd : H2Poly (I := I) (M := M) g P 1 Km
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) :=
    ⟨hKm, by
      simpa only [pow_one] using
        hmcd g₁ P hP htie hδ_le hδ0 hδ⟩
  have hVBTerm : H2Poly (I := I) (M := M) g P 1 Kvm
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁) := by
    refine ⟨hKvm, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁) ≤
        Cv * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) :=
            hvb g₁
      _ ≤ Cv * (Km *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1) :=
        mul_le_mul_of_nonneg_left hMcd.2 hCv
      _ = Kvm * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        simp only [Kvm]
        ring
  have hOmega : H2Poly (I := I) (M := M) g P 3 Ko
      (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g) :=
    ⟨hKo, homega g₁ P hP htie hδ_le hδ0 hδ⟩
  have hIp : H2Poly (I := I) (M := M) g P 3 Kip
      (ipLowCc (I := I) (M := M) g
        (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g)) := by
    refine ⟨hKip, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ipLowCc (I := I) (M := M) g
            (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g)) ≤
        Ci * covariantJetNormSq (I := I) (M := M) g 2
          (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g) := hip _
      _ ≤ Ci * (Ko *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3) :=
        mul_le_mul_of_nonneg_left hOmega.2 hCi
      _ = Kip * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
        simp only [Kip]
        ring
  have hInner :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happA (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁)
        (ipLowCc (I := I) (M := M) g
          (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g)))
      hVBTerm hIp
  have hOuter :=
    hp_app_of (I := I) (M := M) g P Cb hCb
      (happB (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)
        (ccOperatorFieldComp (I := I) (M := M) g 2 1 4
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁)
          (ipLowCc (I := I) (M := M) g
            (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g))))
      hLive hInner
  have hScaled :=
    hp_smul (I := I) (M := M) g P (2 : ℝ) hOuter
  rw [lieCorrectionZeroVectorBundle_eq_expansion (I := I) (M := M) g g₁]
  simpa only [lieCorrectionZeroVectorBundleExpansion, Kvm, Kip, Kinner, Kouter, K,
    Nat.reduceAdd] using hScaled.2

private theorem lieCorrectionZeroVB_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundle (I := I) (M := M) g g₁) ≤
        (D R * A ^ 2) ^ 2 := by
  obtain ⟨Kl, hKl, hlive⟩ :=
    exists_reindexedCometricDoubleTrace_covariantJetNormSq_two_low_bound (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Bm, hBm, hmcd⟩ :=
    mcd_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Bo, hBo, homega⟩ :=
    wOmega_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Cv, hCv, hvb⟩ := vbMcd_h2 (I := I) (M := M) g
  obtain ⟨Ci, hCi, hip⟩ := ip_h2 (I := I) (M := M) g
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 1 4
  obtain ⟨Cb, hCb, happB⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let Z : ℝ → ℝ := fun R =>
    (2 : ℝ) ^ 2 *
      (Cb * (Kl * (1 + R ^ 2)) *
        (Ca * (Cv * (Bm R) ^ 2) * (Ci * (Bo R) ^ 2)))
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hZ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Z R := by
    intro R hR
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg
        (mul_nonneg hCb (mul_nonneg hKl (by positivity)))
        (mul_nonneg
          (mul_nonneg hCa (mul_nonneg hCv (sq_nonneg (Bm R))))
          (mul_nonneg hCi (sq_nonneg (Bo R)))))
  refine ⟨D, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  let L : ℝ := Kl * (1 + R ^ 2)
  let VM : ℝ := Cv * (Bm R) ^ 2
  let IP : ℝ := Ci * (Bo R) ^ 2
  have hL : 0 ≤ L := mul_nonneg hKl (by positivity)
  have hVM : 0 ≤ VM := mul_nonneg hCv (sq_nonneg _)
  have hIP : 0 ≤ IP := mul_nonneg hCi (sq_nonneg _)
  have hLive : H2Poly (I := I) (M := M) g P 0 L
      (reindexedCometricDoubleTrace (I := I) (M := M) g g₁) := by
    refine ⟨hL, ?_⟩
    simpa only [H2Poly, pow_zero, mul_one, L] using
      (hlive g₁ P hP htie hδ_le hδ0 hδ).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hP2) hKl)
  have hMcd : H2Poly (I := I) (M := M) g P 0
      ((Bm R * A) ^ 2)
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [H2Poly, pow_zero, mul_one] using
      hmcd g₁ P hP htie hδ_le hδ0 hδ
        R A hR hA hP2 hP3
  have hVBTerm : H2Poly (I := I) (M := M) g P 0
      (VM * A ^ 2)
      (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁) := by
    refine ⟨mul_nonneg hVM (sq_nonneg A), ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁) ≤
        Cv * covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) :=
        hvb g₁
      _ ≤ Cv * (Bm R * A) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (by simpa only [pow_zero, mul_one] using hMcd.2) hCv
      _ = (VM * A ^ 2) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 0 := by
        simp only [VM, pow_zero, mul_one]
        ring
  have hOmega : H2Poly (I := I) (M := M) g P 0
      ((Bo R * A) ^ 2)
      (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g) := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [H2Poly, pow_zero, mul_one] using
      homega g₁ P hP htie hδ_le hδ0 hδ
        R A hR hA hP2 hP3
  have hIp : H2Poly (I := I) (M := M) g P 0
      (IP * A ^ 2)
      (ipLowCc (I := I) (M := M) g
        (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g)) := by
    refine ⟨mul_nonneg hIP (sq_nonneg A), ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ipLowCc (I := I) (M := M) g
            (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g)) ≤
        Ci * covariantJetNormSq (I := I) (M := M) g 2
          (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g) := hip _
      _ ≤ Ci * (Bo R * A) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (by simpa only [pow_zero, mul_one] using hOmega.2) hCi
      _ = (IP * A ^ 2) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 0 := by
        simp only [IP, pow_zero, mul_one]
        ring
  have hInner :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happA (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁)
        (ipLowCc (I := I) (M := M) g
          (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g)))
      hVBTerm hIp
  have hOuter :=
    hp_app_of (I := I) (M := M) g P Cb hCb
      (happB (reindexedCometricDoubleTrace (I := I) (M := M) g g₁)
        (ccOperatorFieldComp (I := I) (M := M) g 2 1 4
          (lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g g₁)
          (ipLowCc (I := I) (M := M) g
            (deTurckVectorFieldCovector (I := I) (M := M) g g₁ g))))
      hLive hInner
  have hScaled :=
    hp_smul (I := I) (M := M) g P (2 : ℝ) hOuter
  rw [lieCorrectionZeroVectorBundle_eq_expansion (I := I) (M := M) g g₁]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroVectorBundleExpansion (I := I) (M := M) g g₁) ≤
      (2 : ℝ) ^ 2 *
        (Cb * L * (Ca * (VM * A ^ 2) * (IP * A ^ 2))) := by
          simpa only [lieCorrectionZeroVectorBundleExpansion, Nat.zero_add, pow_zero, mul_one]
            using hScaled.2
    _ = Z R * A ^ 4 := by
      simp only [Z, L, VM, IP]
      ring
    _ = (D R * A ^ 2) ^ 2 := by
      rw [mul_pow, show (D R) ^ 2 = Z R by
        simpa only [D] using Real.sq_sqrt (hZ R hR)]
      ring

private theorem lieCorrectionZeroVB_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (lieCorrectionZeroVectorBundle (I := I) (M := M) g g₁) W) ≤
        (D R * A ^ 2) ^ 2 := by
  obtain ⟨Bv, hBv, hv⟩ :=
    lieCorrectionZeroVB_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    app_quad (I := I) (M := M) hDim g
  let D : ℝ → ℝ := fun R => Ca * Bv R * R
  refine ⟨D, fun R hR =>
    mul_nonneg (mul_nonneg hCa (hBv R hR)) hR, ?_⟩
  intro g₁ P W hP htie δ hδ_le hδ0 hδ
    R A hR hA hP2 hP3 hW2
  have hcoeff :=
    hv g₁ P hP htie hδ_le hδ0 hδ
      R A hR hA hP2 hP3
  have hraw := happ
    (lieCorrectionZeroVectorBundle (I := I) (M := M) g g₁) W
    (Bv R) R A (hBv R hR) hR hA hcoeff hW2
  simpa only [D, mul_assoc] using hraw

private theorem lieCorrectionZeroMixedConnection_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnection (I := I) (M := M) g g₁ g) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 5 := by
  obtain ⟨Km, hKm, hmcd⟩ :=
    mcd_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨K2, hK2, ht2⟩ :=
    trace_h2_rf (I := I) (M := M) 2 g hδ₀0 hδ₀
  obtain ⟨K3, hK3, ht3⟩ :=
    trace_h2_rf (I := I) (M := M) 3 g hδ₀0 hδ₀
  obtain ⟨K4, hK4, ht4⟩ :=
    trace_h2_rf (I := I) (M := M) 4 g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 5 3
  obtain ⟨Cb, hCb, happB⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Cc, hCc, happC⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Cd, hCd, happD⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let fr : ℝ := Module.finrank ℝ E
  let Ks2 : ℝ := fr ^ 2 * Km
  let Ks3 : ℝ := fr ^ 3 * Km
  let Ktail : ℝ := Ca * K3 * Ks2
  let Kmid : ℝ := Cb * Ks3 * Ktail
  let Ktraced : ℝ := Cc * K4 * Kmid
  let Khalf : ℝ := Cd * K2 * Ktraced
  let Ksum : ℝ := 2 * (Khalf + Khalf)
  let K : ℝ := (2 : ℝ) ^ 2 * Ksum
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hKs2 : 0 ≤ Ks2 := mul_nonneg (sq_nonneg _) hKm
  have hKs3 : 0 ≤ Ks3 := mul_nonneg (pow_nonneg hfr _) hKm
  have hKtail : 0 ≤ Ktail :=
    mul_nonneg (mul_nonneg hCa hK3) hKs2
  have hKmid : 0 ≤ Kmid :=
    mul_nonneg (mul_nonneg hCb hKs3) hKtail
  have hKtraced : 0 ≤ Ktraced :=
    mul_nonneg (mul_nonneg hCc hK4) hKmid
  have hKhalf : 0 ≤ Khalf :=
    mul_nonneg (mul_nonneg hCd hK2) hKtraced
  have hKsum : 0 ≤ Ksum :=
    mul_nonneg (by norm_num) (add_nonneg hKhalf hKhalf)
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hKsum
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hMcd : H2Poly (I := I) (M := M) g P 1 Km
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) :=
    ⟨hKm, by
      simpa only [pow_one] using
        hmcd g₁ P hP htie hδ_le hδ0 hδ⟩
  have hT2 (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 1 K2
        (reindexedPureTrace g g₁ 2 σ) := by
    refine ⟨hK2, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ 2 σ) ≤
        K2 * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
          ht2 g₁ P hP htie hδ_le hδ0 hδ σ
      _ ≤ K2 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) P))
          hK2
      _ = K2 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hT3 : H2Poly (I := I) (M := M) g P 1 K3
      (reindexedPureTrace g g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) := by
    refine ⟨hK3, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) ≤
        K3 * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
          ht3 g₁ P hP htie hδ_le hδ0 hδ _
      _ ≤ K3 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) P))
          hK3
      _ = K3 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hT4 : H2Poly (I := I) (M := M) g P 1 K4
      (reindexedPureTrace g g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) := by
    refine ⟨hK4, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (reindexedPureTrace g g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) ≤
        K4 * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
          ht4 g₁ P hP htie hδ_le hδ0 hδ _
      _ ≤ K4 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) P))
          hK4
      _ = K4 * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hS2 : H2Poly (I := I) (M := M) g P 1 Ks2
      (slotExtendIter (I := I) (M := M) g 0 3 2
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)) := by
    simpa only [Ks2, fr] using
      hp_slot g P 2 hMcd
  have hS3 : H2Poly (I := I) (M := M) g P 1 Ks3
      (slotExtendIter (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)) := by
    simpa only [Ks3, fr] using
      hp_slot g P 3 hMcd
  have hHalf (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 5 Khalf
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g g₁ g σ) := by
    have hTail :=
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happA
          (reindexedPureTrace g g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)))
        hT3 hS2
    have hMid :=
      hp_app_of (I := I) (M := M) g P Cb hCb
        (happB
          (slotExtendIter (I := I) (M := M) g 0 3 3
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
          (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
            (reindexedPureTrace g g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
            (slotExtendIter (I := I) (M := M) g 0 3 2
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))))
        hS3 hTail
    have hTraced :=
      hp_app_of (I := I) (M := M) g P Cc hCc
        (happC
          (reindexedPureTrace g g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
            (slotExtendIter (I := I) (M := M) g 0 3 3
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
            (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
              (reindexedPureTrace g g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
              (slotExtendIter (I := I) (M := M) g 0 3 2
                (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)))))
        hT4 hMid
    have hLast :=
      hp_app_of (I := I) (M := M) g P Cd hCd
        (happD
          (reindexedPureTrace g g₁ 2 σ)
          (ccOperatorFieldComp (I := I) (M := M) g 2 6 4
            (reindexedPureTrace g g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
              (slotExtendIter (I := I) (M := M) g 0 3 3
                (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
              (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
                (reindexedPureTrace g g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
                (slotExtendIter (I := I) (M := M) g 0 3 2
                  (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))))))
        (hT2 σ) hTraced
    simpa only [lieCorrectionZeroMixedConnectionHalfExpansion, Ktail, Kmid, Ktraced, Khalf,
      Nat.reduceAdd] using hLast
  have hSum :=
    hp_add (I := I) (M := M) g P
      (hHalf lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
      (hHalf (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
  have hScaled :=
    hp_smul (I := I) (M := M) g P (2 : ℝ) hSum
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g g₁ g]
  simpa only [lieCorrectionZeroMixedConnectionExpansion, Ksum, K, Nat.reduceAdd] using hScaled.2

private theorem lieCorrectionZeroMixedConnection_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroMixedConnection (I := I) (M := M) g g₁ g) ≤
        (D R * A ^ 2) ^ 2 := by
  obtain ⟨Bm, hBm, hmcd⟩ :=
    mcd_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨K2, hK2, ht2⟩ :=
    trace_h2_rf (I := I) (M := M) 2 g hδ₀0 hδ₀
  obtain ⟨K3, hK3, ht3⟩ :=
    trace_h2_rf (I := I) (M := M) 3 g hδ₀0 hδ₀
  obtain ⟨K4, hK4, ht4⟩ :=
    trace_h2_rf (I := I) (M := M) 4 g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 5 3
  obtain ⟨Cb, hCb, happB⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Cc, hCc, happC⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Cd, hCd, happD⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let fr : ℝ := Module.finrank ℝ E
  let M0 : ℝ → ℝ := fun R => (Bm R) ^ 2
  let T2 : ℝ → ℝ := fun R => K2 * (1 + R ^ 2)
  let T3 : ℝ → ℝ := fun R => K3 * (1 + R ^ 2)
  let T4 : ℝ → ℝ := fun R => K4 * (1 + R ^ 2)
  let S2 : ℝ → ℝ := fun R => fr ^ 2 * M0 R
  let S3 : ℝ → ℝ := fun R => fr ^ 3 * M0 R
  let Ktail : ℝ → ℝ := fun R => Ca * T3 R * S2 R
  let Kmid : ℝ → ℝ := fun R => Cb * S3 R * Ktail R
  let Ktraced : ℝ → ℝ := fun R => Cc * T4 R * Kmid R
  let Khalf : ℝ → ℝ := fun R => Cd * T2 R * Ktraced R
  let Ksum : ℝ → ℝ := fun R => 2 * (Khalf R + Khalf R)
  let Z : ℝ → ℝ := fun R => (2 : ℝ) ^ 2 * Ksum R
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hM0 : ∀ R, 0 ≤ M0 R := fun R => sq_nonneg _
  have hT2 : ∀ R, 0 ≤ T2 R :=
    fun R => mul_nonneg hK2 (by positivity)
  have hT3 : ∀ R, 0 ≤ T3 R :=
    fun R => mul_nonneg hK3 (by positivity)
  have hT4 : ∀ R, 0 ≤ T4 R :=
    fun R => mul_nonneg hK4 (by positivity)
  have hS2 : ∀ R, 0 ≤ S2 R := fun R => mul_nonneg (sq_nonneg _) (hM0 R)
  have hS3 : ∀ R, 0 ≤ S3 R := fun R => mul_nonneg (pow_nonneg hfr _) (hM0 R)
  have hKtail : ∀ R, 0 ≤ Ktail R :=
    fun R => mul_nonneg (mul_nonneg hCa (hT3 R)) (hS2 R)
  have hKmid : ∀ R, 0 ≤ Kmid R :=
    fun R => mul_nonneg (mul_nonneg hCb (hS3 R)) (hKtail R)
  have hKtraced : ∀ R, 0 ≤ Ktraced R :=
    fun R => mul_nonneg (mul_nonneg hCc (hT4 R)) (hKmid R)
  have hKhalf : ∀ R, 0 ≤ Khalf R :=
    fun R => mul_nonneg (mul_nonneg hCd (hT2 R)) (hKtraced R)
  have hKsum : ∀ R, 0 ≤ Ksum R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hKhalf R) (hKhalf R))
  have hZ : ∀ R, 0 ≤ Z R :=
    fun R => mul_nonneg (sq_nonneg _) (hKsum R)
  refine ⟨D, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  have hMcd : H2Poly (I := I) (M := M) g P 0
      (M0 R * A ^ 2)
      (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) := by
    refine ⟨mul_nonneg (hM0 R) (sq_nonneg A), ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) ≤
        (Bm R * A) ^ 2 :=
          hmcd g₁ P hP htie hδ_le hδ0 hδ
            R A hR hA hP2 hP3
      _ = (M0 R * A ^ 2) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 0 := by
        simp only [M0, pow_zero, mul_one]
        ring
  have hTrace (p : ℕ) (K : ℝ)
      (T : SmoothCcTensor g (p + 2) p)
      (hK : 0 ≤ K)
      (hraw : covariantJetNormSq (I := I) (M := M) g 2 T ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P)) :
      H2Poly (I := I) (M := M) g P 0
        (K * (1 + R ^ 2)) T := by
    refine ⟨mul_nonneg hK (by positivity), ?_⟩
    exact hraw.trans
      (by
        simpa only [pow_zero, mul_one] using
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl hP2) hK)
  have hT2p (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 0 (T2 R)
        (reindexedPureTrace g g₁ 2 σ) := by
    simpa only [T2] using hTrace 2 K2
      (reindexedPureTrace g g₁ 2 σ) hK2
      (ht2 g₁ P hP htie hδ_le hδ0 hδ σ)
  have hT3p :
      H2Poly (I := I) (M := M) g P 0 (T3 R)
        (reindexedPureTrace g g₁ 3
          lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) := by
    simpa only [T3] using hTrace 3 K3
      (reindexedPureTrace g g₁ 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour) hK3
      (ht3 g₁ P hP htie hδ_le hδ0 hδ _)
  have hT4p :
      H2Poly (I := I) (M := M) g P 0 (T4 R)
        (reindexedPureTrace g g₁ 4
          lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) := by
    simpa only [T4] using hTrace 4 K4
      (reindexedPureTrace g g₁ 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne) hK4
      (ht4 g₁ P hP htie hδ_le hδ0 hδ _)
  have hS2p : H2Poly (I := I) (M := M) g P 0
      (S2 R * A ^ 2)
      (slotExtendIter (I := I) (M := M) g 0 3 2
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)) := by
    simpa only [S2, fr, mul_assoc] using hp_slot g P 2 hMcd
  have hS3p : H2Poly (I := I) (M := M) g P 0
      (S3 R * A ^ 2)
      (slotExtendIter (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)) := by
    simpa only [S3, fr, mul_assoc] using hp_slot g P 3 hMcd
  have hHalf (σ : Equiv.Perm (Fin 4)) :
      H2Poly (I := I) (M := M) g P 0
        (Khalf R * A ^ 4)
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g g₁ g σ) := by
    have hTailRaw :=
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happA
          (reindexedPureTrace g g₁ 3
            lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)))
        hT3p hS2p
    have hTail : H2Poly (I := I) (M := M) g P 0
        (Ktail R * A ^ 2)
        (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
          (reindexedPureTrace g g₁ 3
            lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))) := by
      have heq :
          Ca * T3 R * (S2 R * A ^ 2) =
            Ktail R * A ^ 2 := by
        simp only [Ktail]
        ring
      rw [← heq]
      exact hTailRaw
    have hMidRaw :=
      hp_app_of (I := I) (M := M) g P Cb hCb
        (happB
          (slotExtendIter (I := I) (M := M) g 0 3 3
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
          (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
            (reindexedPureTrace g g₁ 3
              lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
            (slotExtendIter (I := I) (M := M) g 0 3 2
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))))
        hS3p hTail
    have hMid : H2Poly (I := I) (M := M) g P 0
        (Kmid R * A ^ 4)
        (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
          (slotExtendIter (I := I) (M := M) g 0 3 3
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
          (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
            (reindexedPureTrace g g₁ 3
              lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
            (slotExtendIter (I := I) (M := M) g 0 3 2
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)))) := by
      have heq :
          Cb * (S3 R * A ^ 2) * (Ktail R * A ^ 2) =
            Kmid R * A ^ 4 := by
        simp only [Kmid]
        ring
      rw [← heq]
      exact hMidRaw
    have hTracedRaw :=
      hp_app_of (I := I) (M := M) g P Cc hCc
        (happC
          (reindexedPureTrace g g₁ 4
            lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
            (slotExtendIter (I := I) (M := M) g 0 3 3
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
            (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
              (reindexedPureTrace g g₁ 3
                lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
              (slotExtendIter (I := I) (M := M) g 0 3 2
                (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g)))))
        hT4p hMid
    have hTraced : H2Poly (I := I) (M := M) g P 0
        (Ktraced R * A ^ 4)
        (ccOperatorFieldComp (I := I) (M := M) g 2 6 4
          (reindexedPureTrace g g₁ 4
            lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
            (slotExtendIter (I := I) (M := M) g 0 3 3
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
            (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
              (reindexedPureTrace g g₁ 3
                lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
              (slotExtendIter (I := I) (M := M) g 0 3 2
                (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))))) := by
      have heq :
          Cc * T4 R * (Kmid R * A ^ 4) =
            Ktraced R * A ^ 4 := by
        simp only [Ktraced]
        ring
      rw [← heq]
      exact hTracedRaw
    have hLastRaw :=
      hp_app_of (I := I) (M := M) g P Cd hCd
        (happD
          (reindexedPureTrace g g₁ 2 σ)
          (ccOperatorFieldComp (I := I) (M := M) g 2 6 4
            (reindexedPureTrace g g₁ 4
              lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 6
              (slotExtendIter (I := I) (M := M) g 0 3 3
                (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))
              (ccOperatorFieldComp (I := I) (M := M) g 2 5 3
                (reindexedPureTrace g g₁ 3
                  lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
                (slotExtendIter (I := I) (M := M) g 0 3 2
                  (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g))))))
        (hT2p σ) hTraced
    have heq :
        Cd * T2 R * (Ktraced R * A ^ 4) =
          Khalf R * A ^ 4 := by
      simp only [Khalf]
      ring
    rw [← heq]
    simpa only [lieCorrectionZeroMixedConnectionHalfExpansion, Nat.zero_add] using hLastRaw
  have hSumRaw :=
    hp_add (I := I) (M := M) g P
      (hHalf lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
      (hHalf (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
  have hSumP : H2Poly (I := I) (M := M) g P 0
      (Ksum R * A ^ 4)
      (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g g₁ g lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g g₁ g
          (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := by
    have heq :
        2 * (Khalf R * A ^ 4 + Khalf R * A ^ 4) =
          Ksum R * A ^ 4 := by
      simp only [Ksum]
      ring
    rw [← heq]
    exact hSumRaw
  have hScaledRaw :=
    hp_smul (I := I) (M := M) g P (2 : ℝ) hSumP
  have hScaled : H2Poly (I := I) (M := M) g P 0
      (Z R * A ^ 4)
      ((2 : ℝ) •
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g g₁ g lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g g₁ g
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) := by
    have heq :
        (2 : ℝ) ^ 2 * (Ksum R * A ^ 4) =
          Z R * A ^ 4 := by
      simp only [Z]
      ring
    rw [← heq]
    exact hScaledRaw
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g g₁ g]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g g₁ g) ≤
      Z R * A ^ 4 := by
        simpa only [lieCorrectionZeroMixedConnectionExpansion, pow_zero, mul_one] using hScaled.2
    _ = (D R * A ^ 2) ^ 2 := by
      rw [mul_pow, show (D R) ^ 2 = Z R by
        simpa only [D] using Real.sq_sqrt (hZ R)]
      ring

private theorem lieCorrectionZeroMixedConnection_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (lieCorrectionZeroMixedConnection (I := I) (M := M) g g₁ g) W) ≤
        (D R * A ^ 2) ^ 2 := by
  obtain ⟨Ba, hBa, ha⟩ :=
    lieCorrectionZeroMixedConnection_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    app_quad (I := I) (M := M) hDim g
  let D : ℝ → ℝ := fun R => Ca * Ba R * R
  refine ⟨D, fun R hR =>
    mul_nonneg (mul_nonneg hCa (hBa R hR)) hR, ?_⟩
  intro g₁ P W hP htie δ hδ_le hδ0 hδ
    R A hR hA hP2 hP3 hW2
  have hcoeff :=
    ha g₁ P hP htie hδ_le hδ0 hδ
      R A hR hA hP2 hP3
  have hraw := happ
    (lieCorrectionZeroMixedConnection (I := I) (M := M) g g₁ g) W
    (Ba R) R A (hBa R hR) hR hA hcoeff hW2
  simpa only [D, mul_assoc] using hraw

private def lcvSigma1 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![0, 5, 2, 1, 3, 4] : Fin 6 → Fin 6) i,
   fun i => (![0, 3, 2, 4, 5, 1] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

private def lcvSigma2 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![4, 0, 2, 1, 3, 5] : Fin 6 → Fin 6) i,
   fun i => (![1, 3, 2, 4, 0, 5] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

private def lcvRiem1
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 6 4
    (pureTrace g g 4)
    (rsDomDomCongrSection (I := I) (M := M) g 2 6 lcvSigma1
      (slotExtendIter (I := I) (M := M) g 0 4 2
        (riemannLoweredCc (I := I) (M := M) g g g)))

private def lcvRiem2
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 6 4
    (pureTrace g g 4)
    (rsDomDomCongrSection (I := I) (M := M) g 2 6 lcvSigma2
      (slotExtendIter (I := I) (M := M) g 0 4 2
        (riemannLoweredCc (I := I) (M := M) g g g)))

private def lcvCurv
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 0 2 4 (lcvRiem1 (I := I) (M := M) g) T +
    ccOperatorFieldComp (I := I) (M := M) g 0 2 4
      (lcvRiem2 (I := I) (M := M) g) T

private def lcvOmega
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 0 3 3
    (slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) gm g))
    (domDomCongrSection (I := I) g (finRotate 3)
      (metricLoweredConnectionDifferenceCoefficient (I := I) g gm))

private def lcvQB
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 0 3 4
    (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gm)
    (lcvOmega (I := I) (M := M) g gm)

private def lcvQA
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 0 3 4
    (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gm)
    (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 3) 1)
      (lcvOmega (I := I) (M := M) g gm))

private def lcvPermA : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 0, 1, 3] : Fin 4 → Fin 4) i,
   fun i => (![1, 2, 0, 3] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def lcvPermB : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![3, 0, 1, 2] : Fin 4 → Fin 4) i,
   fun i => (![1, 2, 3, 0] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def lcvPermC : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![3, 1, 0, 2] : Fin 4 → Fin 4) i,
   fun i => (![2, 1, 3, 0] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def lcvQuad
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 4 :=
  domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1)
      (lcvQB (I := I) (M := M) g gm) +
    lcvQB (I := I) (M := M) g gm +
    domDomCongrSection (I := I) g lcvPermA
      (lcvQA (I := I) (M := M) g gm) +
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 2)
      (lcvQA (I := I) (M := M) g gm) +
    domDomCongrSection (I := I) g lcvPermB
      (lcvQA (I := I) (M := M) g gm) +
    domDomCongrSection (I := I) g lcvPermC
      (lcvQA (I := I) (M := M) g gm)

private def lcvR4
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 0 4 :=
  (-(s / 2) : ℝ) • lcvCurv (I := I) (M := M) g T -
    lcvQuad (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ s)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem lcvR4_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδ hδZ s =
      lcvR4 (I := I) (M := M) g T hδ hδZ s := by
  rfl

private theorem lcvTerm2_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨Kc, hKc, hconn⟩ :=
    conn_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := fr ^ 2 * Kc
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hfr 2) hKc
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hper : ∀ q : ℕ,
      ‖iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)‖ ^ 2 ≤
        fr ^ 2 *
          ‖iteratedCovGrad (I := I) g 1 2 q
            (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 := by
    intro q
    let F : M → ℝ := fun x => fr ^ 2 *
      riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
        ((iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g)).toSection x)
    have hF : MeasureTheory.Integrable F
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [F]
      exact (integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g 1 (2 + q)
        (iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g))).const_mul _
    have hsq := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g 3 (4 + q)
      (iteratedCovGrad (I := I) g 3 4 q
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁))
      F hF (fun x => by
        simpa only [F, fr] using
          deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 (I := I) (M := M) g g₁ q x)
    have hint : (∫ x,
        riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
          ((iteratedCovGrad (I := I) g 1 2 q
            (connectionDifferenceSection (I := I) g₁ g)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
          ‖iteratedCovGrad (I := I) g 1 2 q
            (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    dsimp only [F] at hsq
    rw [MeasureTheory.integral_const_mul, hint] at hsq
    exact hsq
  unfold covariantJetNormSq
  calc
    ∑ q ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)‖ ^ 2 ≤
      ∑ q ∈ Finset.range 3, fr ^ 2 *
        ‖iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => hper q
    _ = fr ^ 2 * ∑ q ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ fr ^ 2 * (Kc *
        (1 + ∑ q ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (hconn g₁ P hP htie hδ_le hδ0 hδ)
        (pow_nonneg hfr 2)
    _ = K * (1 + ∑ q ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 0 2 q P‖ ^ 2) := by
      simp only [K]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem lcvTerm2_h2
    (g : SmoothRiemannianMetric I M) :
    ∀ g₁ : SmoothRiemannianMetric I M,
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceSection (I := I) g₁ g) := by
  intro g₁
  let fr : ℝ := Module.finrank ℝ E
  have hper : ∀ q : ℕ,
      ‖iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)‖ ^ 2 ≤
        fr ^ 2 *
          ‖iteratedCovGrad (I := I) g 1 2 q
            (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 := by
    intro q
    let F : M → ℝ := fun x => fr ^ 2 *
      riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
        ((iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g)).toSection x)
    have hF : MeasureTheory.Integrable F
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [F]
      exact (integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g 1 (2 + q)
        (iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g))).const_mul _
    have hsq := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g 3 (4 + q)
      (iteratedCovGrad (I := I) g 3 4 q
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁))
      F hF (fun x => by
        simpa only [F, fr] using
          deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 (I := I) (M := M) g g₁ q x)
    have hint : (∫ x,
        riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
          ((iteratedCovGrad (I := I) g 1 2 q
            (connectionDifferenceSection (I := I) g₁ g)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
          ‖iteratedCovGrad (I := I) g 1 2 q
            (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def,
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    dsimp only [F] at hsq
    rw [MeasureTheory.integral_const_mul, hint] at hsq
    exact hsq
  unfold covariantJetNormSq
  calc
    ∑ q ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)‖ ^ 2 ≤
      ∑ q ∈ Finset.range 3, fr ^ 2 *
        ‖iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => hper q
    _ = fr ^ 2 * ∑ q ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 1 2 q
          (connectionDifferenceSection (I := I) g₁ g)‖ ^ 2 := by
      rw [Finset.mul_sum]

private theorem lcvTerm2_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁) ≤
        (D R * A) ^ 2 := by
  obtain ⟨Bc, hBc, hconn⟩ :=
    exists_connectionDifferenceSection_jet_two_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let D : ℝ → ℝ := fun R => fr * Bc R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨D, fun R hR => mul_nonneg hfr (hBc R hR), ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁) ≤
      fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
        (connectionDifferenceSection (I := I) g₁ g) := by
          simpa only [fr] using
            lcvTerm2_h2 (I := I) (M := M) g g₁
    _ ≤ fr ^ 2 * (Bc R * A) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (hconn g₁ P hP htie hδ_le hδ0 hδ
          R A hR hA hP2 hP3)
        (sq_nonneg fr)
    _ = (D R * A) ^ 2 := by
      simp only [D]
      ring

private theorem lcvPair_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 2 := by
  obtain ⟨K₂, hK₂, htrace₂⟩ :=
    trace_h2_rf (I := I) (M := M) 2 g hδ₀0 hδ₀
  obtain ⟨K₄, hK₄, htrace₄⟩ :=
    trace_h2_rf (I := I) (M := M) 4 g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 6 4 2
  let K : ℝ := Ca * K₂ * K₄
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hCa hK₂) hK₄
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hP₂ : H2Poly (I := I) (M := M) g P 1 K₂
      (pureTrace g g₁ 2) := by
    refine ⟨hK₂, ?_⟩
    have h :=
      htrace₂ g₁ P hP htie hδ_le hδ0 hδ (Equiv.refl (Fin 4))
    rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at h
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 2) ≤
        K₂ * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := h
      _ ≤ K₂ * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (covariantJetNormSq_mono (I := I) (M := M) g (by omega) P)) hK₂
      _ = K₂ * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hP₄ : H2Poly (I := I) (M := M) g P 1 K₄
      (pureTrace g g₁ 4) := by
    refine ⟨hK₄, ?_⟩
    have h :=
      htrace₄ g₁ P hP htie hδ_le hδ0 hδ (Equiv.refl (Fin 6))
    rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at h
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 4) ≤
        K₄ * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := h
      _ ≤ K₄ * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (covariantJetNormSq_mono (I := I) (M := M) g (by omega) P)) hK₄
      _ = K₄ * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hPair :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happ (pureTrace g g₁ 2)
        (pureTrace g g₁ 4))
      hP₂ hP₄
  rw [cometricDoublePairTraceCoefficient]
  simpa only [K, Nat.reduceAdd] using hPair.2

private theorem lcvPair_h2_low
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g g₁) ≤ B R := by
  obtain ⟨K2, hK2, htrace2⟩ :=
    trace_h2_rf (I := I) (M := M) 2 g hδ₀0 hδ₀
  obtain ⟨K4, hK4, htrace4⟩ :=
    trace_h2_rf (I := I) (M := M) 4 g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 6 4 2
  let B : ℝ → ℝ := fun R =>
    Ca * (K2 * (1 + R ^ 2)) * (K4 * (1 + R ^ 2))
  refine ⟨B, fun R hR =>
    mul_nonneg
      (mul_nonneg hCa (mul_nonneg hK2 (by positivity)))
      (mul_nonneg hK4 (by positivity)), ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R hR hP2
  have hP2tr :
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 2) ≤
        K2 * (1 + R ^ 2) := by
    have h := htrace2 g₁ P hP htie hδ_le hδ0 hδ
      (Equiv.refl (Fin 4))
    rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at h
    exact h.trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hP2) hK2)
  have hP4tr :
      covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 4) ≤
        K4 * (1 + R ^ 2) := by
    have h := htrace4 g₁ P hP htie hδ_le hδ0 hδ
      (Equiv.refl (Fin 6))
    rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots] at h
    exact h.trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hP2) hK4)
  rw [cometricDoublePairTraceCoefficient]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 6 4 2
          (pureTrace g g₁ 2)
          (pureTrace g g₁ 4)) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 2) *
        covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace g g₁ 4) :=
      happ _ _
    _ ≤ Ca * (K2 * (1 + R ^ 2)) *
        (K4 * (1 + R ^ 2)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hP2tr hCa) hP4tr
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
          (pureTrace g g₁ 4))
        (mul_nonneg hCa (mul_nonneg hK2 (by positivity)))
    _ = B R := by rfl

theorem exists_ricciConnectionDerivativeTransposedCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g g₁ W) ≤
        (B R * (1 + A)) ^ 2 := by
  obtain ⟨Kf, hKf, hfull⟩ :=
    full_slot_h2_low (I := I) (M := M) g 1
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cw, hCw, happW⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  obtain ⟨Cm, hCm, hmono⟩ :=
    curvMono_h2 (I := I) (M := M) hDim g
  let Kpair : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (cometricDoublePairTraceCoefficient g g)
  obtain ⟨Kd, hKd, hdag⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Co, hCo, happO⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let Zw : ℝ → ℝ := fun R => Cw * (Kf * (1 + R ^ 2)) * R ^ 2
  let Zt : ℝ → ℝ := fun R => 4 * Cm * Kpair * Zw R
  let L : ℝ → ℝ := fun R => Co * Zt R * Kd
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hZw : ∀ R : ℝ, 0 ≤ R → 0 ≤ Zw R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg hCw (mul_nonneg hKf (add_nonneg (by norm_num) (sq_nonneg R))))
      (sq_nonneg R)
  have hKpair : 0 ≤ Kpair :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hZt : ∀ R : ℝ, 0 ≤ R → 0 ≤ Zt R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCm) hKpair)
      (hZw R hR)
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCo (hZt R hR)) hKd
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P W hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3 hW2
  have hFull : covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) ≤
      Kf * (1 + R ^ 2) := by
    refine (hfull g₁ P hP htie hδ_le hδ0 hδ).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hP2) hKf
  have hWeight : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g g₁ W) ≤ Zw R := by
    rw [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight]
    refine (happW _ _).trans ?_
    calc
      Cw * covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) *
          covariantJetNormSq (I := I) (M := M) g 2 W ≤
        Cw * (Kf * (1 + R ^ 2)) * R ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hFull hCw) hW2
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W)
            (mul_nonneg hCw (mul_nonneg hKf
              (add_nonneg (by norm_num) (sq_nonneg R))))
      _ = Zw R := rfl
  have hMono (σ : Equiv.Perm (Fin 4)) :
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g g₁ W σ) ≤
        Cm * Kpair * Zw R := by
    rw [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial]
    calc
      _ ≤ Cm * covariantJetNormSq (I := I) (M := M) g 2
            (cometricDoublePairTraceCoefficient g g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g g₁ W) := by
              exact hmono g
                (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g g₁ W) σ
      _ ≤ Cm * Kpair * Zw R :=
        mul_le_mul le_rfl hWeight
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCm hKpair)
  have hTrans : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g g₁ W) ≤ Zt R := by
    rw [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient]
    refine (covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
            (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M)
              g g₁ W RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation) +
          covariantJetNormSq (I := I) (M := M) g 2
            (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M)
              g g₁ W RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) ≤
        2 * (Cm * Kpair * Zw R + Cm * Kpair * Zw R) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hMono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation)
              (hMono RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) (by norm_num)
      _ = Zt R := by simp only [Zt]; ring
  have hDag : covariantJetNormSq (I := I) (M := M) g 2
      (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁) ≤
      Kd * (1 + A ^ 2) := by
    refine (hdag g₁ P hP htie hδ_le hδ0 hδ).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hKd
  rw [RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient]
  refine (happO _ _).trans ?_
  calc
    Co * covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g g₁ W) *
        covariantJetNormSq (I := I) (M := M) g 2
          (RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g g₁) ≤
      Co * Zt R * (Kd * (1 + A ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTrans hCo) hDag
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (mul_nonneg hCo (hZt R hR))
    _ = L R * (1 + A ^ 2) := by simp only [L]; ring
    _ ≤ L R * (1 + A) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (hL R hR)
      nlinarith only [hA]
    _ = (B R * (1 + A)) ^ 2 := by
      rw [mul_pow, show B R ^ 2 = L R by
        simpa only [B] using Real.sq_sqrt (hL R hR)]

private theorem lieSecondOrderExpansion_sobolev_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R : ℝ) (_hR0 : 0 ≤ R) (_hR1 : R ≤ 1)
        (_hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieDecomposition2 (I := I) (M := M) g T hδ hδZ s) ≤
        (C * R) ^ 2 := by
  obtain ⟨Cm, hCm, hmono⟩ :=
    curvMono_h2 (I := I) (M := M) hDim g
  obtain ⟨Bp, hBp, hpair⟩ :=
    lcvPair_h2_low (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let Z : ℝ := 10 * Cm * Bp 1
  let C : ℝ := Real.sqrt Z
  have hZ : 0 ≤ Z :=
    mul_nonneg (mul_nonneg (by norm_num) hCm)
      (hBp 1 (by norm_num))
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R hR0 hR1 hT2 s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hP2one := (MetricPathCoefficient.radial_jet_le hs hT2).trans
    (pow_le_pow_left₀ hR0 hR1 2)
  have hPair :
      covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g gm) ≤ Bp 1 :=
    hpair gm P hP htie hδ_le hδ0 hδP
      1 (by norm_num) hP2one
  have hsymm : ccTensor02Symm (I := I) (M := M) g T = T :=
    ccTensor02Symm_eq_self (I := I) (M := M) g T hT
  let V : Fin 3 → SmoothCcTensor g 4 2 := fun i =>
    curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gm
      (ccTensorUnitValueSection (I := I) (M := M) g
        (ccTensor02Symm (I := I) (M := M) g T))
      (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
        (ccTensor02Symm (I := I) (M := M) g T)) (lieDecompositionQ i)
  let U : Fin 3 → SmoothCcTensor g 4 2 := fun i =>
    lieDecompositionEps i • V i
  have hV (i : Fin 3) :
      covariantJetNormSq (I := I) (M := M) g 2 (V i) ≤
        Cm * Bp 1 * R ^ 2 := by
    dsimp only [V]
    rw [hsymm]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (curvatureDecompositionMonomialCoeffField
            (I := I) (M := M) g gm
            (ccTensorUnitValueSection (I := I) (M := M) g T)
            (ccTensorUnitValueSection_contMDiff
              (I := I) (M := M) g T) (lieDecompositionQ i)) ≤
        Cm * covariantJetNormSq (I := I) (M := M) g 2
            (cometricDoublePairTraceCoefficient g gm) *
          covariantJetNormSq (I := I) (M := M) g 2 T :=
        hmono gm T (lieDecompositionQ i)
      _ ≤ Cm * Bp 1 *
          covariantJetNormSq (I := I) (M := M) g 2 T :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPair hCm)
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T)
      _ ≤ Cm * Bp 1 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hT2
          (mul_nonneg hCm (hBp 1 (by norm_num)))
  have hU (i : Fin 3) :
      covariantJetNormSq (I := I) (M := M) g 2 (U i) ≤
        Cm * Bp 1 * R ^ 2 := by
    dsimp only [U]
    rw [covariantJetNormSq_smul]
    have heps : lieDecompositionEps i ^ 2 = (1 : ℝ) := by
      fin_cases i <;> norm_num [lieDecompositionEps]
    rw [heps, one_mul]
    exact hV i
  have hdecomposition :
      lieDecomposition2 (I := I) (M := M) g T hδ hδZ s =
        s • (U 0 + U 1 + U 2) := by
    rw [lieDecomposition2,
      deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight]
    simp only [Fin.sum_univ_three, U, V, gm]
  have h01 :
      covariantJetNormSq (I := I) (M := M) g 2 (U 0 + U 1) ≤
        4 * (Cm * Bp 1 * R ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (U 0 + U 1) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 (U 0) +
            covariantJetNormSq (I := I) (M := M) g 2 (U 1)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 (U 0) (U 1)
      _ ≤ 4 * (Cm * Bp 1 * R ^ 2) := by
        nlinarith only [hU 0, hU 1]
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2 (U 0 + U 1 + U 2) ≤
        10 * (Cm * Bp 1 * R ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (U 0 + U 1 + U 2) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 (U 0 + U 1) +
            covariantJetNormSq (I := I) (M := M) g 2 (U 2)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 (U 0 + U 1) (U 2)
      _ ≤ 10 * (Cm * Bp 1 * R ^ 2) := by
        nlinarith only [h01, hU 2]
  rw [hdecomposition]
  refine (MetricPathCoefficient.radial_jet_le hs hsum).trans (le_of_eq ?_)
  have hsqrt : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ
  simp only [C, Z, mul_pow, hsqrt]
  ring

private theorem ricciTop_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P T : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R : ℝ) (_hR0 : 0 ≤ R)
        (_hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ 1)
        (_hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T) ≤
        (C * R) ^ 2 := by
  obtain ⟨Kf, hKf, hfull⟩ :=
    full_slot_h2_low (I := I) (M := M) g 1
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cw, hCw, happW⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  obtain ⟨Cm, hCm, hmono⟩ :=
    curvMono_h2 (I := I) (M := M) hDim g
  let Kpair : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (cometricDoublePairTraceCoefficient g g)
  obtain ⟨Kc, hKc, hconn⟩ :=
    connLow_h2_low (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cd, hCd, happD⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 4 4 4
  let Kperm : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  let fr : ℝ := Module.finrank ℝ E
  obtain ⟨Co, hCo, happO⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 4 4 2
  let Kw : ℝ := Cw * (2 * Kf)
  let Km : ℝ := Cm * Kpair * Kw
  let Kt : ℝ := 4 * Km
  let Kd : ℝ := Cd * Kperm * (fr * (2 * Kc))
  let Z : ℝ := Co * Kt * Kd
  let C : ℝ := Real.sqrt Z
  have hKpair : 0 ≤ Kpair :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hKperm : 0 ≤ Kperm :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hKw : 0 ≤ Kw :=
    mul_nonneg hCw (mul_nonneg (by norm_num) hKf)
  have hKm : 0 ≤ Km := mul_nonneg (mul_nonneg hCm hKpair) hKw
  have hKt : 0 ≤ Kt := mul_nonneg (by norm_num) hKm
  have hKd : 0 ≤ Kd :=
    mul_nonneg (mul_nonneg hCd hKperm)
      (mul_nonneg hfr (mul_nonneg (by norm_num) hKc))
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg hCo hKt) hKd
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro gm P T hP htie δ hδ_le hδ0 hδ R hR0 hP2 hT2
  have hFull :
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gm)) ≤
        2 * Kf := by
    calc
      _ ≤ Kf * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
        hfull gm P hP htie hδ_le hδ0 hδ
      _ ≤ 2 * Kf := by nlinarith only [hP2, hKf]
  have hWeight :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T) ≤
        Kw * R ^ 2 := by
    rw [ricciConnectionDifferenceDerivativeMetricWeight]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gm)) T) ≤
        Cw * covariantJetNormSq (I := I) (M := M) g 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gm)) *
          covariantJetNormSq (I := I) (M := M) g 2 T := by
        simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
          happW
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gm)) T
      _ ≤ Cw * (2 * Kf) * R ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hFull hCw) hT2
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T)
          (mul_nonneg hCw (mul_nonneg (by norm_num) hKf))
      _ = Kw * R ^ 2 := by simp only [Kw]
  have hMono (σ : Equiv.Perm (Fin 4)) :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm T σ) ≤
        Km * R ^ 2 := by
    rw [ricciConnectionDifferenceDerivativeTransposedMonomial]
    calc
      _ ≤ Cm * covariantJetNormSq (I := I) (M := M) g 2
            (cometricDoublePairTraceCoefficient g g) *
          covariantJetNormSq (I := I) (M := M) g 2
            (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T) :=
        hmono g (ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T) σ
      _ ≤ Cm * Kpair * (Kw * R ^ 2) := by
        simpa only [Kpair] using
          mul_le_mul_of_nonneg_left hWeight
            (mul_nonneg hCm hKpair)
      _ = Km * R ^ 2 := by simp only [Km]; ring
  have hTrans :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T) ≤
        Kt * R ^ 2 := by
    rw [ricciConnectionDifferenceDerivativeTransposedCoefficient]
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2
            (ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm T ricciConnectionDifferenceDerivativeCyclicPermutation) +
          covariantJetNormSq (I := I) (M := M) g 2
            (ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm T ricciConnectionDifferenceDerivativeFirstPairSwap)) :=
        covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _
      _ ≤ 4 * (Km * R ^ 2) := by
        nlinarith only [hMono ricciConnectionDifferenceDerivativeCyclicPermutation, hMono ricciConnectionDifferenceDerivativeFirstPairSwap]
      _ = Kt * R ^ 2 := by simp only [Kt]; ring
  have hConn :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) ≤ 2 * Kc := by
    calc
      _ ≤ Kc * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
        hconn gm P hP htie hδ_le hδ0 hδ
      _ ≤ 2 * Kc := by nlinarith only [hP2, hKc]
  have hSlot :
      covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 3 3
            (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) ≤
        fr * (2 * Kc) := by
    calc
      _ ≤ (Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g 3 3 _
      _ ≤ fr * (2 * Kc) :=
        mul_le_mul_of_nonneg_left hConn hfr
  have hDag :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm) ≤ Kd := by
    rw [ricciConnectionPrincipalCoefficient]
    calc
      _ ≤ Cd * covariantJetNormSq (I := I) (M := M) g 2
            (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation) *
          covariantJetNormSq (I := I) (M := M) g 2
            (slotExtend (I := I) (M := M) g 3 3
              (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)) :=
        happD _ _
      _ ≤ Cd * Kperm * (fr * (2 * Kc)) := by
        simpa only [Kperm] using
          mul_le_mul_of_nonneg_left hSlot
            (mul_nonneg hCd hKperm)
      _ = Kd := by rfl
  rw [ricciConnectionDifferenceTopOrderCoefficient]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 4 4 2
          (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)
          (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)) ≤
      Co * covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T) *
        covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm) :=
      happO _ _
    _ ≤ Co * (Kt * R ^ 2) * Kd := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hTrans hCo) hDag
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
          (ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm))
        (mul_nonneg hCo (mul_nonneg hKt (sq_nonneg R)))
    _ = Z * R ^ 2 := by simp only [Z]; ring
    _ = (C * R) ^ 2 := by
      rw [mul_pow, show C ^ 2 = Z by
        simpa only [C] using Real.sq_sqrt hZ]

omit [NeZero (Module.finrank ℝ E)] in
private theorem lcvCurv_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ T : SmoothCcTensor g 0 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (lcvCurv (I := I) (M := M) g T) ≤
          K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 4
  let K₁ : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (lcvRiem1 (I := I) (M := M) g)
  let K₂ : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (lcvRiem2 (I := I) (M := M) g)
  let K : ℝ := 2 * (Ca * K₁ * 1 + Ca * K₂ * 1)
  have hK₁ : 0 ≤ K₁ :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK₂ : 0 ≤ K₂ :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num)
      (add_nonneg
        (mul_nonneg (mul_nonneg hCa hK₁) (by norm_num))
        (mul_nonneg (mul_nonneg hCa hK₂) (by norm_num)))
  refine ⟨K, hK, ?_⟩
  intro T
  have hT : H2Poly (I := I) (M := M) g T 1 1 T := by
    refine ⟨by norm_num, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
        covariantJetNormSq (I := I) (M := M) g 3 T :=
          covariantJetNormSq_mono (I := I) (M := M) g (by omega) T
      _ ≤ 1 * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 1 := by
        simp only [one_mul, pow_one]
        linarith
  have hR₁ :
      H2Poly (I := I) (M := M) g T 0 K₁
        (lcvRiem1 (I := I) (M := M) g) := by
    simpa only [K₁] using
      hp_const (I := I) (M := M) g T
        (lcvRiem1 (I := I) (M := M) g)
  have hR₂ :
      H2Poly (I := I) (M := M) g T 0 K₂
        (lcvRiem2 (I := I) (M := M) g) := by
    simpa only [K₂] using
      hp_const (I := I) (M := M) g T
        (lcvRiem2 (I := I) (M := M) g)
  have hA :=
    hp_app_of (I := I) (M := M) g T Ca hCa
      (happ (lcvRiem1 (I := I) (M := M) g) T)
      hR₁ hT
  have hB :=
    hp_app_of (I := I) (M := M) g T Ca hCa
      (happ (lcvRiem2 (I := I) (M := M) g) T)
      hR₂ hT
  have hSum := hp_add (I := I) (M := M) g T hA hB
  simpa only [lcvCurv, K, Nat.zero_add, mul_one, pow_one] using hSum.2

omit [NeZero (Module.finrank ℝ E)] in
private theorem lcvCurv_h2_lin
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ T : SmoothCcTensor g 0 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (lcvCurv (I := I) (M := M) g T) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 T := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 4
  let K1 : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (lcvRiem1 (I := I) (M := M) g)
  let K2 : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (lcvRiem2 (I := I) (M := M) g)
  let K : ℝ := 2 * Ca * (K1 + K2)
  have hK1 : 0 ≤ K1 :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK2 : 0 ≤ K2 :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) hCa)
      (add_nonneg hK1 hK2)
  refine ⟨K, hK, ?_⟩
  intro T
  let Y1 : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 2 4
      (lcvRiem1 (I := I) (M := M) g) T
  let Y2 : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 2 4
      (lcvRiem2 (I := I) (M := M) g) T
  have hY1 :
      covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤
        Ca * K1 * covariantJetNormSq (I := I) (M := M) g 2 T := by
    simpa only [Y1, K1, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (lcvRiem1 (I := I) (M := M) g) T
  have hY2 :
      covariantJetNormSq (I := I) (M := M) g 2 Y2 ≤
        Ca * K2 * covariantJetNormSq (I := I) (M := M) g 2 T := by
    simpa only [Y2, K2, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (lcvRiem2 (I := I) (M := M) g) T
  change covariantJetNormSq (I := I) (M := M) g 2 (Y1 + Y2) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (Y1 + Y2) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2 Y1 +
        covariantJetNormSq (I := I) (M := M) g 2 Y2) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 Y1 Y2
    _ ≤ 2 * (Ca * K1 * covariantJetNormSq (I := I) (M := M) g 2 T +
        Ca * K2 * covariantJetNormSq (I := I) (M := M) g 2 T) :=
      mul_le_mul_of_nonneg_left (add_le_add hY1 hY2) (by norm_num)
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 T := by
      simp only [K]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem raise0_l2_sq
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) (q : ℕ) :
    ‖iteratedCovGrad (I := I) g 1 1 q
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g 0 2 q W‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
    (I := I) (M := M) g 0 W q x

omit [NeZero (Module.finrank ℝ E)] in
private theorem raise0_jet
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) (m : ℕ) :
    covariantJetNormSq (I := I) (M := M) g m
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W) =
      covariantJetNormSq (I := I) (M := M) g m W := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  exact raise0_l2_sq (I := I) (M := M) g W q

omit [NeZero (Module.finrank ℝ E)] in
private theorem fullRev_slot_h3
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v),
      covariantJetNormSq (I := I) (M := M) g 3
          (slotInsertEndoCc (I := I) (M := M) g s
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  let fr : ℝ := Module.finrank ℝ E
  let B : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 3
      (slotInsertEndoCc (I := I) (M := M) g 0
        (metricComparisonEndomorphismField (I := I) (M := M) g g))
  let K : ℝ := fr ^ s * (2 * (B + 1))
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hB : 0 ≤ B :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g _
  have hK : 0 ≤ K :=
    mul_nonneg (pow_nonneg hfr s)
      (mul_nonneg (by norm_num) (add_nonneg hB (by norm_num)))
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hrev0 :
      covariantJetNormSq (I := I) (M := M) g 3
          (slotInsertEndoCc (I := I) (M := M) g 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
        2 * (B + covariantJetNormSq (I := I) (M := M) g 3 P) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 3
          (slotInsertEndoCc (I := I) (M := M) g 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) =
        covariantJetNormSq (I := I) (M := M) g 3
          (omRecoverEndoCc (I := I) g g₁) := by
            rw [fullRev0_eq (I := I) (M := M) g g₁]
      _ = covariantJetNormSq (I := I) (M := M) g 3
          (slotInsertEndoCc (I := I) (M := M) g 0
              (metricComparisonEndomorphismField (I := I) (M := M) g g) +
            cometricRaiseSlot0Field (I := I) (M := M) g 0
              (ccTensor02Symm (I := I) (M := M) g P)) := by
            rw [omRecover_add (I := I) (M := M) g g₁ P htie]
      _ ≤ 2 * (
          covariantJetNormSq (I := I) (M := M) g 3
            (slotInsertEndoCc (I := I) (M := M) g 0
              (metricComparisonEndomorphismField (I := I) (M := M) g g)) +
          covariantJetNormSq (I := I) (M := M) g 3
            (cometricRaiseSlot0Field (I := I) (M := M) g 0
              (ccTensor02Symm (I := I) (M := M) g P))) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 3 _ _
      _ = 2 * (B + covariantJetNormSq (I := I) (M := M) g 3 P) := by
        rw [hsymm, raise0_jet (I := I) (M := M) g P 3]
  have hP3 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 3 P :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g P
  have hbase :
      B + covariantJetNormSq (I := I) (M := M) g 3 P ≤
        (B + 1) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
    nlinarith only [mul_nonneg hB hP3]
  calc
    covariantJetNormSq (I := I) (M := M) g 3
        (slotInsertEndoCc (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
      fr ^ s * covariantJetNormSq (I := I) (M := M) g 3
        (slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) := by
      simpa only [fr] using
        covariantJetNormSq_slotInsertEndoCc_le g s 3
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)
    _ ≤ fr ^ s *
        (2 * (B + covariantJetNormSq (I := I) (M := M) g 3 P)) :=
      mul_le_mul_of_nonneg_left hrev0 (pow_nonneg hfr s)
    _ ≤ fr ^ s *
        (2 * ((B + 1) *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 P))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbase (by norm_num))
        (pow_nonneg hfr s)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
      simp only [K]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem fullRev_slot_h2_low
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v),
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g s
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  let fr : ℝ := Module.finrank ℝ E
  let B : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2
      (slotInsertEndoCc (I := I) (M := M) g 0
        (metricComparisonEndomorphismField (I := I) (M := M) g g))
  let K : ℝ := fr ^ s * (2 * (B + 1))
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hB : 0 ≤ B :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (pow_nonneg hfr s)
      (mul_nonneg (by norm_num) (add_nonneg hB (by norm_num)))
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie
  have hsymm : ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hrev0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
        2 * (B + covariantJetNormSq (I := I) (M := M) g 2 P) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) =
        covariantJetNormSq (I := I) (M := M) g 2
          (omRecoverEndoCc (I := I) g g₁) := by
            rw [fullRev0_eq (I := I) (M := M) g g₁]
      _ = covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0
              (metricComparisonEndomorphismField (I := I) (M := M) g g) +
            cometricRaiseSlot0Field (I := I) (M := M) g 0
              (ccTensor02Symm (I := I) (M := M) g P)) := by
            rw [omRecover_add (I := I) (M := M) g g₁ P htie]
      _ ≤ 2 * (
          covariantJetNormSq (I := I) (M := M) g 2
            (slotInsertEndoCc (I := I) (M := M) g 0
              (metricComparisonEndomorphismField (I := I) (M := M) g g)) +
          covariantJetNormSq (I := I) (M := M) g 2
            (cometricRaiseSlot0Field (I := I) (M := M) g 0
              (ccTensor02Symm (I := I) (M := M) g P))) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ = 2 * (B + covariantJetNormSq (I := I) (M := M) g 2 P) := by
        rw [hsymm, raise0_jet (I := I) (M := M) g P 2]
  have hP2 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 2 P :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hbase :
      B + covariantJetNormSq (I := I) (M := M) g 2 P ≤
        (B + 1) *
          (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
    nlinarith only [mul_nonneg hB hP2]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
      fr ^ s * covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) := by
      simpa only [fr] using
        covariantJetNormSq_slotInsertEndoCc_le g s 2
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)
    _ ≤ fr ^ s *
        (2 * (B + covariantJetNormSq (I := I) (M := M) g 2 P)) :=
      mul_le_mul_of_nonneg_left hrev0 (pow_nonneg hfr s)
    _ ≤ fr ^ s *
        (2 * ((B + 1) *
          (1 + covariantJetNormSq (I := I) (M := M) g 2 P))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbase (by norm_num))
        (pow_nonneg hfr s)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
      simp only [K]
      ring

private theorem lcvOmega_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvOmega (I := I) (M := M) g g₁) ≤
        (D R * A) ^ 2 := by
  obtain ⟨Kr, hKr, hrev⟩ :=
    fullRev_slot_h2_low (I := I) (M := M) g 2
  obtain ⟨Bl, hBl, hlower⟩ :=
    connLower_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let Z : ℝ → ℝ := fun R => Ca * (Kr * (1 + R ^ 2))
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R) * Bl R
  have hZ : ∀ R : ℝ, 0 ≤ Z R :=
    fun R => mul_nonneg hCa
      (mul_nonneg hKr (by positivity))
  refine ⟨D, fun R hR =>
    mul_nonneg (Real.sqrt_nonneg _) (hBl R hR), ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  have hR0 : H2Poly (I := I) (M := M) g P 0
      (Kr * (1 + R ^ 2))
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) := by
    refine ⟨mul_nonneg hKr (by positivity), ?_⟩
    simpa only [pow_zero, mul_one] using
      (hrev g₁ P hP htie).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hP2) hKr)
  have hL0 : H2Poly (I := I) (M := M) g P 0
      ((Bl R * A) ^ 2)
      (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [pow_zero, mul_one] using
      hlower g₁ P hP htie hδ_le hδ0 hδ
        R A hR hA hP2 hP3
  have hL :=
    hp_domperm (I := I) (M := M) g P (finRotate 3) hL0
  have hOut :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happ
        (slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g))
        (domDomCongrSection (I := I) g (finRotate 3)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁)))
      hR0 hL
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lcvOmega (I := I) (M := M) g g₁) ≤
      Ca * (Kr * (1 + R ^ 2)) * (Bl R * A) ^ 2 := by
        simpa only [lcvOmega, Nat.zero_add, pow_zero, mul_one] using hOut.2
    _ = (D R * A) ^ 2 := by
      have hsqrt : (Real.sqrt (Z R)) ^ 2 = Z R :=
        Real.sq_sqrt (hZ R)
      simp only [D, mul_pow, hsqrt, Z]
      ring

private theorem lcvOmega_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvOmega (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 := by
  obtain ⟨Kr, hKr, hrev⟩ :=
    fullRev_slot_h3 (I := I) (M := M) g 2
  obtain ⟨Kl, hKl, hlower⟩ :=
    connLower_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  let K : ℝ := Ca * Kr * Kl
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hCa hKr) hKl
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hR : H2Poly (I := I) (M := M) g P 1 Kr
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) := by
    refine ⟨hKr, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) ≤
        covariantJetNormSq (I := I) (M := M) g 3
          (slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g)) :=
          covariantJetNormSq_mono (I := I) (M := M) g (by omega) _
      _ ≤ Kr * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
        hrev g₁ P hP htie
      _ = Kr * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
        rw [pow_one]
  have hL0 : H2Poly (I := I) (M := M) g P 2 Kl
      (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁) := by
    refine ⟨hKl, ?_⟩
    exact hlower g₁ P hP htie hδ_le hδ0 hδ
  have hL :=
    hp_domperm (I := I) (M := M) g P (finRotate 3) hL0
  have hOut :=
    hp_app_of (I := I) (M := M) g P Ca hCa
      (happ
        (slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g))
        (domDomCongrSection (I := I) g (finRotate 3)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g g₁)))
      hR hL
  simpa only [lcvOmega, K, Nat.reduceAdd] using hOut.2

private theorem lcvQuad_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvQuad (I := I) (M := M) g g₁) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 4 := by
  obtain ⟨Kb, hKb, harm⟩ :=
    lcvTerm2_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ko, hKo, homega⟩ :=
    lcvOmega_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  let Kq : ℝ := Ca * Kb * Ko
  let K₂ : ℝ := 2 * (Kq + Kq)
  let K₃ : ℝ := 2 * (K₂ + Kq)
  let K₄ : ℝ := 2 * (K₃ + Kq)
  let K₅ : ℝ := 2 * (K₄ + Kq)
  let K : ℝ := 2 * (K₅ + Kq)
  have hKq : 0 ≤ Kq := mul_nonneg (mul_nonneg hCa hKb) hKo
  have hK₂ : 0 ≤ K₂ :=
    mul_nonneg (by norm_num) (add_nonneg hKq hKq)
  have hK₃ : 0 ≤ K₃ :=
    mul_nonneg (by norm_num) (add_nonneg hK₂ hKq)
  have hK₄ : 0 ≤ K₄ :=
    mul_nonneg (by norm_num) (add_nonneg hK₃ hKq)
  have hK₅ : 0 ≤ K₅ :=
    mul_nonneg (by norm_num) (add_nonneg hK₄ hKq)
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg hK₅ hKq)
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hB : H2Poly (I := I) (M := M) g P 1 Kb
      (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁) := by
    refine ⟨hKb, ?_⟩
    simpa only [pow_one] using
      harm g₁ P hP htie hδ_le hδ0 hδ
  have hO : H2Poly (I := I) (M := M) g P 3 Ko
      (lcvOmega (I := I) (M := M) g g₁) := by
    refine ⟨hKo, ?_⟩
    exact homega g₁ P hP htie hδ_le hδ0 hδ
  have hQB : H2Poly (I := I) (M := M) g P 4 Kq
      (lcvQB (I := I) (M := M) g g₁) := by
    simpa only [lcvQB, Kq, Nat.reduceAdd] using
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happ (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)
          (lcvOmega (I := I) (M := M) g g₁))
        hB hO
  have hOs :=
    hp_domperm (I := I) (M := M) g P
      (Equiv.swap (0 : Fin 3) 1) hO
  have hQA : H2Poly (I := I) (M := M) g P 4 Kq
      (lcvQA (I := I) (M := M) g g₁) := by
    simpa only [lcvQA, Kq, Nat.reduceAdd] using
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happ (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)
          (domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 3) 1)
            (lcvOmega (I := I) (M := M) g g₁)))
        hB hOs
  have h₁ :=
    hp_domperm (I := I) (M := M) g P
      (Equiv.swap (0 : Fin 4) 1) hQB
  have h₃ :=
    hp_domperm (I := I) (M := M) g P lcvPermA hQA
  have h₄ :=
    hp_domperm (I := I) (M := M) g P
      (Equiv.swap (0 : Fin 4) 2) hQA
  have h₅ :=
    hp_domperm (I := I) (M := M) g P lcvPermB hQA
  have h₆ :=
    hp_domperm (I := I) (M := M) g P lcvPermC hQA
  have h12 := hp_add (I := I) (M := M) g P h₁ hQB
  have h123 := hp_add (I := I) (M := M) g P h12 h₃
  have h1234 := hp_add (I := I) (M := M) g P h123 h₄
  have h12345 := hp_add (I := I) (M := M) g P h1234 h₅
  have h123456 := hp_add (I := I) (M := M) g P h12345 h₆
  simpa only [lcvQuad, Kq, K₂, K₃, K₄, K₅, K] using h123456.2

private theorem lcvQuad_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvQuad (I := I) (M := M) g g₁) ≤
        (D R * A ^ 2) ^ 2 := by
  obtain ⟨Db, hDb, harm⟩ :=
    lcvTerm2_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Do, hDo, homega⟩ :=
    lcvOmega_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  let Kq : ℝ → ℝ := fun R =>
    Ca * (Db R) ^ 2 * (Do R) ^ 2
  let K₂ : ℝ → ℝ := fun R => 2 * (Kq R + Kq R)
  let K₃ : ℝ → ℝ := fun R => 2 * (K₂ R + Kq R)
  let K₄ : ℝ → ℝ := fun R => 2 * (K₃ R + Kq R)
  let K₅ : ℝ → ℝ := fun R => 2 * (K₄ R + Kq R)
  let K : ℝ → ℝ := fun R => 2 * (K₅ R + Kq R)
  let D : ℝ → ℝ := fun R => Real.sqrt (K R)
  have hKq : ∀ R : ℝ, 0 ≤ Kq R :=
    fun R => mul_nonneg
      (mul_nonneg hCa (sq_nonneg _)) (sq_nonneg _)
  have hK₂ : ∀ R : ℝ, 0 ≤ K₂ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hKq R) (hKq R))
  have hK₃ : ∀ R : ℝ, 0 ≤ K₃ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₂ R) (hKq R))
  have hK₄ : ∀ R : ℝ, 0 ≤ K₄ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₃ R) (hKq R))
  have hK₅ : ∀ R : ℝ, 0 ≤ K₅ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₄ R) (hKq R))
  have hK : ∀ R : ℝ, 0 ≤ K R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₅ R) (hKq R))
  refine ⟨D, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ R A hR hA hP2 hP3
  have reweight {r s : ℕ} {S : SmoothCcTensor g r s}
      {X Y : ℝ} (hXY : X = Y)
      (hS : H2Poly (I := I) (M := M) g P 0 X S) :
      H2Poly (I := I) (M := M) g P 0 Y S := by
    rwa [← hXY]
  have hB : H2Poly (I := I) (M := M) g P 0
      ((Db R * A) ^ 2)
      (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁) := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [pow_zero, mul_one] using
      harm g₁ P hP htie hδ_le hδ0 hδ
        R A hR hA hP2 hP3
  have hO : H2Poly (I := I) (M := M) g P 0
      ((Do R * A) ^ 2)
      (lcvOmega (I := I) (M := M) g g₁) := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [pow_zero, mul_one] using
      homega g₁ P hP htie hδ_le hδ0 hδ
        R A hR hA hP2 hP3
  have hQB0 : H2Poly (I := I) (M := M) g P 0
      (Ca * (Db R * A) ^ 2 * (Do R * A) ^ 2)
      (lcvQB (I := I) (M := M) g g₁) := by
    simpa only [lcvQB, Nat.zero_add] using
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happ (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)
          (lcvOmega (I := I) (M := M) g g₁))
        hB hO
  have hqeq :
      Ca * (Db R * A) ^ 2 * (Do R * A) ^ 2 =
        Kq R * A ^ 4 := by
    simp only [Kq]
    ring
  have hQB := reweight hqeq hQB0
  have hOs :=
    hp_domperm (I := I) (M := M) g P
      (Equiv.swap (0 : Fin 3) 1) hO
  have hQA0 : H2Poly (I := I) (M := M) g P 0
      (Ca * (Db R * A) ^ 2 * (Do R * A) ^ 2)
      (lcvQA (I := I) (M := M) g g₁) := by
    simpa only [lcvQA, Nat.zero_add] using
      hp_app_of (I := I) (M := M) g P Ca hCa
        (happ (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g₁)
          (domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 3) 1)
            (lcvOmega (I := I) (M := M) g g₁)))
        hB hOs
  have hQA := reweight hqeq hQA0
  have h₁ :=
    hp_domperm (I := I) (M := M) g P
      (Equiv.swap (0 : Fin 4) 1) hQB
  have h₃ :=
    hp_domperm (I := I) (M := M) g P lcvPermA hQA
  have h₄ :=
    hp_domperm (I := I) (M := M) g P
      (Equiv.swap (0 : Fin 4) 2) hQA
  have h₅ :=
    hp_domperm (I := I) (M := M) g P lcvPermB hQA
  have h₆ :=
    hp_domperm (I := I) (M := M) g P lcvPermC hQA
  have h12eq :
      2 * (Kq R * A ^ 4 + Kq R * A ^ 4) =
        K₂ R * A ^ 4 := by
    simp only [K₂]
    ring
  have h12 := reweight h12eq
    (hp_add (I := I) (M := M) g P h₁ hQB)
  have h123eq :
      2 * (K₂ R * A ^ 4 + Kq R * A ^ 4) =
        K₃ R * A ^ 4 := by
    simp only [K₃]
    ring
  have h123 := reweight h123eq
    (hp_add (I := I) (M := M) g P h12 h₃)
  have h1234eq :
      2 * (K₃ R * A ^ 4 + Kq R * A ^ 4) =
        K₄ R * A ^ 4 := by
    simp only [K₄]
    ring
  have h1234 := reweight h1234eq
    (hp_add (I := I) (M := M) g P h123 h₄)
  have h12345eq :
      2 * (K₄ R * A ^ 4 + Kq R * A ^ 4) =
        K₅ R * A ^ 4 := by
    simp only [K₅]
    ring
  have h12345 := reweight h12345eq
    (hp_add (I := I) (M := M) g P h1234 h₅)
  have h123456eq :
      2 * (K₅ R * A ^ 4 + Kq R * A ^ 4) =
        K R * A ^ 4 := by
    simp only [K]
    ring
  have h123456 := reweight h123456eq
    (hp_add (I := I) (M := M) g P h12345 h₆)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lcvQuad (I := I) (M := M) g g₁) ≤
      K R * A ^ 4 := by
        simpa only [lcvQuad, pow_zero, mul_one] using h123456.2
    _ = (D R * A ^ 2) ^ 2 := by
      have hsqrt : (Real.sqrt (K R)) ^ 2 = K R :=
        Real.sq_sqrt (hK R)
      simp only [D, mul_pow, hsqrt]
      ring

private theorem lcvR4_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1),
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvR4 (I := I) (M := M) g T hδ hδZ s) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 4 := by
  obtain ⟨Kc, hKc, hcurv⟩ :=
    lcvCurv_h2 (I := I) (M := M) hDim g
  obtain ⟨Kq, hKq, hquad⟩ :=
    lcvQuad_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  let K : ℝ := 2 * (Kc + Kq)
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg hKc hKq)
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ s hs
  have ⟨hs0, hs1⟩ := hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hpow := MetricPathCoefficient.radial_jet_weight_le T 3 hs 4
  have hC : H2Poly (I := I) (M := M) g T 1 Kc
      (lcvCurv (I := I) (M := M) g T) := by
    refine ⟨hKc, ?_⟩
    simpa only [pow_one] using hcurv T
  have hCs :=
    hp_raise (I := I) (M := M) g T (by omega : 1 ≤ 4)
      (hp_smul (I := I) (M := M) g T (-(s / 2) : ℝ) hC)
  have hscale : (-(s / 2) : ℝ) ^ 2 ≤ 1 := by
    nlinarith only [hs0, hs1]
  have hscaleK : (-(s / 2) : ℝ) ^ 2 * Kc ≤ Kc := by
    calc
      (-(s / 2) : ℝ) ^ 2 * Kc ≤ 1 * Kc :=
        mul_le_mul_of_nonneg_right hscale hKc
      _ = Kc := one_mul Kc
  have hA : H2Poly (I := I) (M := M) g T 4 Kc
      ((-(s / 2) : ℝ) • lcvCurv (I := I) (M := M) g T) := by
    refine ⟨hKc, le_trans hCs.2 ?_⟩
    exact mul_le_mul_of_nonneg_right hscaleK
      (pow_nonneg
        (by
          linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T]) 4)
  have hQ : H2Poly (I := I) (M := M) g T 4 Kq
      (lcvQuad (I := I) (M := M) g gm) := by
    refine ⟨hKq, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvQuad (I := I) (M := M) g gm) ≤
        Kq * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 4 :=
          hquad gm P hP htie hδ_le hδ0 hδP
      _ ≤ Kq * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow hKq
  have hSub := hp_sub (I := I) (M := M) g T hA hQ
  simpa only [lcvR4, gm, K] using hSub.2

private theorem lcvR4_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvR4 (I := I) (M := M) g T hδ hδZ s) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Kc, hKc, hcurv⟩ :=
    lcvCurv_h2_lin (I := I) (M := M) hDim g
  obtain ⟨Dq, hDq, hquad⟩ :=
    lcvQuad_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  let Z : ℝ → ℝ := fun R => 2 * (Kc + (Dq R) ^ 2)
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hZ : ∀ R : ℝ, 0 ≤ Z R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg hKc (sq_nonneg _))
  refine ⟨D, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3 s hs
  have ⟨hs0, hs1⟩ := hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hP3 := MetricPathCoefficient.radial_jet_le hs hT3
  have hT2A :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hCurv :
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvCurv (I := I) (M := M) g T) ≤
        Kc * A ^ 2 :=
    (hcurv T).trans
      (mul_le_mul_of_nonneg_left hT2A hKc)
  have hscale : (-(s / 2) : ℝ) ^ 2 ≤ 1 := by
    nlinarith only [hs0, hs1]
  have hScaled :
      covariantJetNormSq (I := I) (M := M) g 2
          ((-(s / 2) : ℝ) •
            lcvCurv (I := I) (M := M) g T) ≤
        Kc * A ^ 2 := by
    rw [covariantJetNormSq_smul]
    calc
      (-(s / 2) : ℝ) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 2
            (lcvCurv (I := I) (M := M) g T) ≤
        (-(s / 2) : ℝ) ^ 2 * (Kc * A ^ 2) :=
          mul_le_mul_of_nonneg_left hCurv (sq_nonneg _)
      _ ≤ 1 * (Kc * A ^ 2) :=
        mul_le_mul_of_nonneg_right hscale
          (mul_nonneg hKc (sq_nonneg _))
      _ = Kc * A ^ 2 := one_mul _
  have hQuad :
      covariantJetNormSq (I := I) (M := M) g 2
          (lcvQuad (I := I) (M := M) g gm) ≤
        (Dq R * A ^ 2) ^ 2 :=
    hquad gm P hP htie hδ_le hδ0 hδP
      R A hR hA hP2 hP3
  let X : ℝ := A + A ^ 2
  have hA3 : 0 ≤ A * A ^ 2 :=
    mul_nonneg hA (sq_nonneg A)
  have hA2X : A ^ 2 ≤ X ^ 2 := by
    simp only [X]
    nlinarith only [sq_nonneg A, hA3]
  have hA4X : A ^ 4 ≤ X ^ 2 := by
    simp only [X]
    nlinarith only [sq_nonneg A, hA3]
  have hdom :
      2 * (Kc * A ^ 2 + (Dq R * A ^ 2) ^ 2) ≤
        Z R * X ^ 2 := by
    have hc :=
      mul_le_mul_of_nonneg_left hA2X hKc
    have hq :=
      mul_le_mul_of_nonneg_left hA4X (sq_nonneg (Dq R))
    simp only [Z]
    nlinarith only [hc, hq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (lcvR4 (I := I) (M := M) g T hδ hδZ s) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2
          ((-(s / 2) : ℝ) •
            lcvCurv (I := I) (M := M) g T) +
        covariantJetNormSq (I := I) (M := M) g 2
          (lcvQuad (I := I) (M := M) g gm)) := by
            simpa only [lcvR4, gm] using
              covariantJetNormSq_sub_le (I := I) (M := M) g 2
                ((-(s / 2) : ℝ) •
                  lcvCurv (I := I) (M := M) g T)
                (lcvQuad (I := I) (M := M) g gm)
    _ ≤ 2 * (Kc * A ^ 2 + (Dq R * A ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hScaled hQuad) (by norm_num)
    _ ≤ Z R * X ^ 2 := hdom
    _ = (D R * (A + A ^ 2)) ^ 2 := by
      have hsqrt : (Real.sqrt (Z R)) ^ 2 = Z R :=
        Real.sq_sqrt (hZ R)
      simp only [D, X, mul_pow, hsqrt]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit sigmaCompactSpace in
private theorem edgePair_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
        lieDecompositionQ lieDecompositionEps s =
      deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M)
        g T hδ hδZ
          ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
            Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
              Equiv.swap (0 : Fin 4) 1,
            Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
          ![(-1 : ℝ), -1, 1] s := by
  rfl

private theorem lieCov_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1),
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              lieDecompositionQ lieDecompositionEps s) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 := by
  obtain ⟨Kp, hKp, hpair⟩ :=
    lcvPair_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kr, hKr, hr4⟩ :=
    lcvR4_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := Ca * Kp * (fr ^ 2 * Kr)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hCa hKp) (mul_nonneg (sq_nonneg _) hKr)
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hpow := MetricPathCoefficient.radial_jet_weight_le T 3 hs 2
  have hPair : H2Poly (I := I) (M := M) g T 2 Kp
      (cometricDoublePairTraceCoefficient g gm) := by
    refine ⟨hKp, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (cometricDoublePairTraceCoefficient g gm) ≤
        Kp * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 2 :=
          hpair gm P hP htie hδ_le hδ0 hδP
      _ ≤ Kp * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow hKp
  have hR4 : H2Poly (I := I) (M := M) g T 4 Kr
      (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδ hδZ s) := by
    refine ⟨hKr, ?_⟩
    rw [lcvR4_eq (I := I) (M := M) g T hδ hδZ s]
    exact hr4 T hT hδ_le hδ0 hδ hδZ hs
  have hSlot :=
    hp_slot g T 2 hR4
  have hPerm :=
    hp_rsperm (I := I) (M := M) g T pairTracePermutation hSlot
  have hApp :=
    hp_app_of (I := I) (M := M) g T Ca hCa
      (happ (cometricDoublePairTraceCoefficient g gm)
        (rsDomDomCongrSection (I := I) (M := M) g 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδ hδZ s))))
      hPair hPerm
  have hNeg :=
    hp_smul (I := I) (M := M) g T (-1 : ℝ) hApp
  rw [edgePair_eq (I := I) (M := M) g T hδ hδZ s]
  rw [lieCov_residual (I := I) (M := M)
    g T hδ_lt hδ hδZ hT hs]
  simpa only [K, fr, gm, Nat.reduceAdd, neg_sq, one_pow, one_mul]
    using hNeg.2

private theorem lieCov_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              lieDecompositionQ lieDecompositionEps s) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Bp, hBp, hpair⟩ :=
    lcvPair_h2_low (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Dr, hDr, hr4⟩ :=
    lcvR4_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ → ℝ := fun R => Ca * Bp R * (fr ^ 2 * (Dr R) ^ 2)
  let D : ℝ → ℝ := fun R => Real.sqrt (Z R)
  refine ⟨D, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3 s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hPair : H2Poly (I := I) (M := M) g T 0 (Bp R)
      (cometricDoublePairTraceCoefficient g gm) := by
    refine ⟨hBp R hR, ?_⟩
    simpa only [pow_zero, mul_one] using
      hpair gm P hP htie hδ_le hδ0 hδP R hR hP2
  have hR4 : H2Poly (I := I) (M := M) g T 0
      ((Dr R * (A + A ^ 2)) ^ 2)
      (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδ hδZ s) := by
    refine ⟨sq_nonneg _, ?_⟩
    rw [lcvR4_eq (I := I) (M := M) g T hδ hδZ s]
    simpa only [pow_zero, mul_one] using
      hr4 T hT hδ_le hδ0 hδ hδZ
        R A hR hA hT2 hT3 hs
  have hSlot :=
    hp_slot g T 2 hR4
  have hPerm :=
    hp_rsperm (I := I) (M := M) g T pairTracePermutation hSlot
  have hApp :=
    hp_app_of (I := I) (M := M) g T Ca hCa
      (happ (cometricDoublePairTraceCoefficient g gm)
        (rsDomDomCongrSection (I := I) (M := M) g 2 6 pairTracePermutation
          (slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδ hδZ s))))
      hPair hPerm
  have hNeg :=
    hp_smul (I := I) (M := M) g T (-1 : ℝ) hApp
  have hZR : 0 ≤ Z R := by
    exact mul_nonneg
      (mul_nonneg hCa (hBp R hR))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [edgePair_eq (I := I) (M := M) g T hδ hδZ s]
  rw [lieCov_residual (I := I) (M := M)
    g T hδ_lt hδ hδZ hT hs]
  calc
    _ ≤ (-1 : ℝ) ^ 2 *
        (Ca * Bp R *
          (fr ^ 2 * (Dr R * (A + A ^ 2)) ^ 2)) *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 0 := hNeg.2
    _ = (D R * (A + A ^ 2)) ^ 2 := by
      have hsqrt : (Real.sqrt (Z R)) ^ 2 = Z R :=
        Real.sq_sqrt hZR
      simp only [D, Z, pow_zero, mul_one, neg_sq, one_pow,
        mul_pow, hsqrt]
      ring

private theorem lieCov_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T W : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ R ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g -
              deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
                lieDecompositionQ lieDecompositionEps s) W) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Bl, hBl, hlie⟩ :=
    lieCov_h2_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  let C : ℝ := Real.sqrt Ca
  let D : ℝ → ℝ := fun R => C * Bl R * R
  refine ⟨D, fun R hR =>
    mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (hBl R hR)) hR, ?_⟩
  intro T W hT δ hδ_le hδ0 hδ hδZ
    R A hR hA hT2 hT3 hW2 s hs
  let Φ : SmoothCcTensor g 2 2 :=
    deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g -
      deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
        lieDecompositionQ lieDecompositionEps s
  have hΦ :
      covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
        (Bl R * (A + A ^ 2)) ^ 2 :=
    hlie T hT hδ_le hδ0 hδ hδZ
      R A hR hA hT2 hT3 hs
  have hW0 :
      0 ≤ covariantJetNormSq (I := I) (M := M) g 2 W :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
        Ca * (Bl R * (A + A ^ 2)) ^ 2 * R ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W := by
            simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using happ Φ W
      _ ≤ Ca * (Bl R * (A + A ^ 2)) ^ 2 * R ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hΦ hCa) hW2 hW0
          (mul_nonneg hCa (sq_nonneg _))
  change covariantJetNormSq (I := I) (M := M) g 2
      (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2 Φ W) ≤
      Ca * (Bl R * (A + A ^ 2)) ^ 2 * R ^ 2 := hraw
    _ = (D R * (A + A ^ 2)) ^ 2 := by
      rw [show Ca = C ^ 2 by
        simpa only [C] using (Real.sq_sqrt hCa).symm]
      simp only [D]
      ring

omit sigmaCompactSpace in
private theorem selfBase_decomp
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathIntegrand (I := I) (M := M) g g T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      ((((-2 : ℝ) • symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
          (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              lieDecompositionQ lieDecompositionEps s)) +
        lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
        lieCorrectionZeroRiemann (I := I) (M := M) g gm := by
  rw [selfLow_good (I := I) (M := M)
    g g T hT hδ_lt hδ hδZ hs]
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Q := deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
    lieDecompositionQ lieDecompositionEps s
  have hlie := lieCorrectionZero_decomposition (I := I) (M := M) g gm g Q
  calc
    _ = (-2 : ℝ) • symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
        (deTurckLieCoeffField (I := I) (M := M) g gm g +
          lieCorrectionZeroField (I := I) (M := M) g gm g - Q) := by
      simp only [gm, Q]
      abel
    _ = (-2 : ℝ) • symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
        ((deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g - Q) +
          (deTurckLieEndoTermField (I := I) (M := M) g gm g -
            deTurckLieEndoTermField (I := I) (M := M) g gm g) +
          ((((lieCorrectionZeroInsertion (I := I) (M := M) g gm g -
                lieCorrectionZeroInsertion (I := I) (M := M) g gm g) +
              lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm)) := by
      rw [hlie]
    _ = _ := by
      simp only [sub_self, zero_add, add_zero]
      abel

private theorem rhsSelf_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (pathIntegrand (I := I) (M := M) g g T hδ hδZ s) T) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Dr, hDr, hric⟩ :=
    ricciGood_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Dl, hDl, hlie⟩ :=
    lieCov_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Dv, hDv, hvb⟩ :=
    lieCorrectionZeroVB_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Da, hDa, hamix⟩ :=
    lieCorrectionZeroMixedConnection_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Dc, hDc, hriem⟩ :=
    lieCorrectionZeroRiem_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  let Kr : ℝ → ℝ := fun R => (Dr R) ^ 2
  let Kl : ℝ → ℝ := fun R => (Dl R) ^ 2
  let Kv : ℝ → ℝ := fun R => (Dv R) ^ 2
  let Ka : ℝ → ℝ := fun R => (Da R) ^ 2
  let Kc : ℝ := Dc ^ 2
  let Krs : ℝ → ℝ := fun R => (-2 : ℝ) ^ 2 * Kr R
  let K₂ : ℝ → ℝ := fun R => 2 * (Krs R + Kl R)
  let K₃ : ℝ → ℝ := fun R => 2 * (K₂ R + Kv R)
  let K₄ : ℝ → ℝ := fun R => 2 * (K₃ R + Ka R)
  let K : ℝ → ℝ := fun R => 2 * (K₄ R + Kc)
  let D : ℝ → ℝ := fun R => Real.sqrt (K R)
  have hKr : ∀ R : ℝ, 0 ≤ Kr R := fun R => sq_nonneg _
  have hKl : ∀ R : ℝ, 0 ≤ Kl R := fun R => sq_nonneg _
  have hKv : ∀ R : ℝ, 0 ≤ Kv R := fun R => sq_nonneg _
  have hKa : ∀ R : ℝ, 0 ≤ Ka R := fun R => sq_nonneg _
  have hKc : 0 ≤ Kc := sq_nonneg _
  have hKrs : ∀ R : ℝ, 0 ≤ Krs R :=
    fun R => mul_nonneg (sq_nonneg _) (hKr R)
  have hK₂ : ∀ R : ℝ, 0 ≤ K₂ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hKrs R) (hKl R))
  have hK₃ : ∀ R : ℝ, 0 ≤ K₃ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₂ R) (hKv R))
  have hK₄ : ∀ R : ℝ, 0 ≤ K₄ R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₃ R) (hKa R))
  have hK : ∀ R : ℝ, 0 ≤ K R :=
    fun R => mul_nonneg (by norm_num)
      (add_nonneg (hK₄ R) hKc)
  refine ⟨D, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3 s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let X : ℝ := A + A ^ 2
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hP3 := MetricPathCoefficient.radial_jet_le hs hT3
  have hT2A :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hA2X : A ^ 2 ≤ X := by
    simp only [X]
    linarith
  have reweight {r s : ℕ} {S : SmoothCcTensor g r s}
      {U V : ℝ} (hUV : U = V)
      (hS : H2Poly (I := I) (M := M) g T 0 U S) :
      H2Poly (I := I) (M := M) g T 0 V S := by
    rwa [← hUV]
  let Ric : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) T
  have hRic0 : H2Poly (I := I) (M := M) g T 0
      ((Dr R * X) ^ 2) Ric := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [Ric, X, pow_zero, mul_one] using
      hric gm P T hP hT htie hδ_le hδ0 hδP
        R A hR hA hP2 hP3 hT2
  have hrEq : (Dr R * X) ^ 2 = Kr R * X ^ 2 := by
    simp only [Kr]
    ring
  have hRic := reweight hrEq hRic0
  let Lie : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
          lieDecompositionQ lieDecompositionEps s) T
  have hLie0 : H2Poly (I := I) (M := M) g T 0
      ((Dl R * X) ^ 2) Lie := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [Lie, gm, X, pow_zero, mul_one] using
      hlie T T hT hδ_le hδ0 hδ hδZ
        R A hR hA hT2 hT3 hT2 hs
  have hlEq : (Dl R * X) ^ 2 = Kl R * X ^ 2 := by
    simp only [Kl]
    ring
  have hLie := reweight hlEq hLie0
  let VB : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) T
  have hVBraw :=
    hvb gm P T hP htie hδ_le hδ0 hδP
      R A hR hA hP2 hP3 hT2
  have hVBmono :
      (Dv R * A ^ 2) ^ 2 ≤ (Dv R * X) ^ 2 :=
    pow_le_pow_left₀
      (mul_nonneg (hDv R hR) (sq_nonneg A))
      (mul_le_mul_of_nonneg_left hA2X (hDv R hR)) 2
  have hVB0 : H2Poly (I := I) (M := M) g T 0
      ((Dv R * X) ^ 2) VB := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [VB, pow_zero, mul_one] using
      hVBraw.trans hVBmono
  have hvEq : (Dv R * X) ^ 2 = Kv R * X ^ 2 := by
    simp only [Kv]
    ring
  have hVB := reweight hvEq hVB0
  let AMix : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) T
  have hAMixRaw :=
    hamix gm P T hP htie hδ_le hδ0 hδP
      R A hR hA hP2 hP3 hT2
  have hAMixMono :
      (Da R * A ^ 2) ^ 2 ≤ (Da R * X) ^ 2 :=
    pow_le_pow_left₀
      (mul_nonneg (hDa R hR) (sq_nonneg A))
      (mul_le_mul_of_nonneg_left hA2X (hDa R hR)) 2
  have hAMix0 : H2Poly (I := I) (M := M) g T 0
      ((Da R * X) ^ 2) AMix := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [AMix, pow_zero, mul_one] using
      hAMixRaw.trans hAMixMono
  have haEq : (Da R * X) ^ 2 = Ka R * X ^ 2 := by
    simp only [Ka]
    ring
  have hAMix := reweight haEq hAMix0
  let Riem : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g gm) T
  have hRiem0 : H2Poly (I := I) (M := M) g T 0
      ((Dc * X) ^ 2) Riem := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [Riem, X, pow_zero, mul_one] using
      hriem gm P T hP htie hδ_le hδ0 hδP
        A hA hP3 hT2A
  have hcEq : (Dc * X) ^ 2 = Kc * X ^ 2 := by
    simp only [Kc]
    ring
  have hRiem := reweight hcEq hRiem0
  have hRicS0 :=
    hp_smul (I := I) (M := M) g T (-2 : ℝ) hRic
  have hrsEq :
      (-2 : ℝ) ^ 2 * (Kr R * X ^ 2) =
        Krs R * X ^ 2 := by
    simp only [Krs]
    ring
  have hRicS := reweight hrsEq hRicS0
  have h12eq :
      2 * (Krs R * X ^ 2 + Kl R * X ^ 2) =
        K₂ R * X ^ 2 := by
    simp only [K₂]
    ring
  have h12 := reweight h12eq
    (hp_add (I := I) (M := M) g T hRicS hLie)
  have h123eq :
      2 * (K₂ R * X ^ 2 + Kv R * X ^ 2) =
        K₃ R * X ^ 2 := by
    simp only [K₃]
    ring
  have h123 := reweight h123eq
    (hp_add (I := I) (M := M) g T h12 hVB)
  have h1234eq :
      2 * (K₃ R * X ^ 2 + Ka R * X ^ 2) =
        K₄ R * X ^ 2 := by
    simp only [K₄]
    ring
  have h1234 := reweight h1234eq
    (hp_add (I := I) (M := M) g T h123 hAMix)
  have h12345eq :
      2 * (K₄ R * X ^ 2 + Kc * X ^ 2) =
        K R * X ^ 2 := by
    simp only [K]
    ring
  have h12345 := reweight h12345eq
    (hp_add (I := I) (M := M) g T h1234 hRiem)
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (pathIntegrand (I := I) (M := M) g g T hδ hδZ s) T) ≤
        K R * X ^ 2 := by
    rw [selfBase_decomp (I := I) (M := M)
      g T hT hδ_lt hδ hδZ hs]
    simpa only [gm, P, Ric, Lie, VB, AMix, Riem,
      operatorFieldApplication_add_left, operatorFieldApplication_smul_left, pow_zero, mul_one]
      using h12345.2
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (pathIntegrand (I := I) (M := M) g g T hδ hδZ s) T) ≤
      K R * X ^ 2 := hraw
    _ = (D R * (A + A ^ 2)) ^ 2 := by
      have hsqrt : (Real.sqrt (K R)) ^ 2 = K R :=
        Real.sq_sqrt (hK R)
      simp only [D, X, mul_pow, hsqrt]

private theorem selfInt_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (selfLowInt (I := I) (M := M) g g T
              (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ) T) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨D, hD, hcoeff⟩ :=
    rhsSelf_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨D, hD, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  let Φ : ℝ → SmoothCcTensor g 2 2 :=
    pathIntegrand (I := I) (M := M) g g T hδ hδZ
  let Ψ : ℝ → SmoothCcTensor g 0 2 :=
    fun s => ccOperatorFieldComp (I := I) (M := M) g 0 2 2 (Φ s) T
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hΦ : JointlySmoothCcTensorFamily (I := I) g 2 2 S Φ := by
    exact selfLow_joint g g T hδ hδZ
  have hTjoint : JointlySmoothCcTensorFamily (I := I) g 0 2 S (fun _ : ℝ => T) :=
    JointlySmoothCcTensorFamily.const (I := I) g T
  have hΨ : JointlySmoothCcTensorFamily (I := I) g 0 2 S Ψ := by
    simpa only [Ψ] using
      JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hΦ hTjoint
  have hB : 0 ≤ D R * (A + A ^ 2) :=
    mul_nonneg (hD R hR) (add_nonneg hA (sq_nonneg A))
  have hpath := pathIntegralCoeffField_jetL2_le g 0 2 (Finset.range (2 + 1))
    Ψ S metricPerturbationPathDomain_isOpen hSI hΨ
    (fun s hs => by
      simpa only [Ψ, Φ, operatorFieldComposition_zero_eq_operatorFieldApply, covariantJetNormSq] using
        hcoeff T hT hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3 hs)
  have hcomm := pathIntegralCoeffField_comp_right g Φ T S
    metricPerturbationPathDomain_isOpen hSI hΦ
  rw [← hcomm, operatorFieldComposition_zero_eq_operatorFieldApply] at hpath
  simpa only [selfLowInt, S, Φ, covariantJetNormSq] using hpath

omit [NeZero (Module.finrank ℝ E)] in
private theorem curvC0_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SmoothCcTensor g 0 2) (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (metricPrincipalDefectCurvCoeff (I := I) g g) T) ≤
        (D * (A + A ^ 2)) ^ 2 := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 2
  let F : SmoothCcTensor g 2 2 :=
    metricPrincipalDefectCurvCoeff (I := I) g g
  let JF : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F
  let K : ℝ := C * JF
  let D : ℝ := Real.sqrt K
  have hJF : 0 ≤ JF :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have hK : 0 ≤ K := mul_nonneg hC hJF
  refine ⟨D, Real.sqrt_nonneg _, ?_⟩
  intro T A hA hT3
  have hT2 :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hX :
      A ^ 2 ≤ (A + A ^ 2) ^ 2 := by
    have hAX : A ≤ A + A ^ 2 := by nlinarith only [sq_nonneg A]
    exact pow_le_pow_left₀ hA hAX 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g g) T) ≤
      C * JF * covariantJetNormSq (I := I) (M := M) g 2 T := by
        simpa only [F, JF, operatorFieldComposition_zero_eq_operatorFieldApply] using happ F T
    _ ≤ C * JF * A ^ 2 :=
      mul_le_mul_of_nonneg_left hT2 hK
    _ ≤ K * (A + A ^ 2) ^ 2 := by
      simpa only [K] using mul_le_mul_of_nonneg_left hX hK
    _ = (D * (A + A ^ 2)) ^ 2 := by
      rw [mul_pow, show D ^ 2 = K by
        simpa only [D] using Real.sq_sqrt hK]

private theorem lowC0_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 2 2
            (lowerScaleActionCoefficients (I := I) (M := M) g g T
              (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).zeroOrderCoefficient T) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Di, hDi, hint⟩ :=
    selfInt_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Df, hDf, hfixed⟩ :=
    curvC0_act_tame (I := I) (M := M) hDim g
  let K : ℝ → ℝ := fun R => 2 * (Di R ^ 2 + Df ^ 2)
  let D : ℝ → ℝ := fun R => Real.sqrt (K R)
  have hK : ∀ R : ℝ, 0 ≤ K R := fun R =>
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨D, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  let X : ℝ := A + A ^ 2
  let U : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (selfLowInt (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ) T
  let V : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (metricPrincipalDefectCurvCoeff (I := I) g g) T
  have hU :
      covariantJetNormSq (I := I) (M := M) g 2 U ≤ (Di R * X) ^ 2 := by
    simpa only [U, X] using
      hint T hT hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  have hV :
      covariantJetNormSq (I := I) (M := M) g 2 V ≤ (Df * X) ^ 2 := by
    simpa only [V, X] using hfixed T A hA hT3
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2
          (lowerScaleActionCoefficients (I := I) (M := M) g g T
            (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).zeroOrderCoefficient T) =
      covariantJetNormSq (I := I) (M := M) g 2 (U + V) := by
        simp only [lowerScaleActionCoefficients, operatorFieldApplication_add_left, U, V]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 U +
        covariantJetNormSq (I := I) (M := M) g 2 V) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 U V
    _ ≤ 2 * ((Di R * X) ^ 2 + (Df * X) ^ 2) := by
      gcongr
    _ = (D R * X) ^ 2 := by
      have hDsq : (D R) ^ 2 = K R := by
        simpa only [D] using Real.sq_sqrt (hK R)
      simp only [mul_pow, hDsq, K]
      ring

private theorem rhsOne_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (_hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 3 2
            (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδ hδZ s)
            (iteratedCovGrad (I := I) g 0 2 1 T)) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨Br0, Br1, hBr0, hBr1, hric⟩ :=
    exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g hδ₀
  obtain ⟨Bl0, Bl1, hBl0, hBl1, hlie⟩ :=
    deTurckLieFirstOrder_h2_tame_bound (I := I) (M := M) hDim g g hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 2
  let C : ℝ := Real.sqrt Ca
  let B0 : ℝ → ℝ := fun R => 4 * Br0 R + 2 * Bl0 R
  let B1 : ℝ → ℝ := fun R => 4 * Br1 R + 2 * Bl1 R
  let D : ℝ → ℝ := fun R => C * (B0 R + B1 R)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = Ca := by
    simpa only [C] using Real.sq_sqrt hCa
  have hB0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R := by
    intro R hR
    exact add_nonneg
      (mul_nonneg (by norm_num) (hBr0 R hR))
      (mul_nonneg (by norm_num) (hBl0 R hR))
  have hB1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R := by
    intro R hR
    exact add_nonneg
      (mul_nonneg (by norm_num) (hBr1 R hR))
      (mul_nonneg (by norm_num) (hBl1 R hR))
  refine ⟨D, fun R hR =>
    mul_nonneg hC (add_nonneg (hB0 R hR) (hB1 R hR)), ?_⟩
  intro T δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3 s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Ar : ℝ := Br0 R + Br1 R * A
  let Al : ℝ := Bl0 R + Bl1 R * A
  let B : ℝ := 4 * Ar + 2 * Al
  let X : ℝ := A + A ^ 2
  let Φ : SmoothCcTensor g 3 2 :=
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδ hδZ s
  let W : SmoothCcTensor g 0 3 :=
    iteratedCovGrad (I := I) g 0 2 1 T
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨htie, hδP⟩ := MetricPathCoefficient.radial_metric g T hδ_lt hδ hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hP3 := MetricPathCoefficient.radial_jet_le hs hT3
  have hAr : 0 ≤ Ar :=
    add_nonneg (hBr0 R hR) (mul_nonneg (hBr1 R hR) hA)
  have hAl : 0 ≤ Al :=
    add_nonneg (hBl0 R hR) (mul_nonneg (hBl1 R hR) hA)
  have hRic :
      covariantJetNormSq (I := I) (M := M) g 2
          (linearizedRicciConnectionDifferenceOrder1CoeffField
            (I := I) (M := M) g gm) ≤ Ar ^ 2 := by
    simpa only [covariantJetNormSq, Ar] using
      hric gm P htie hδ_le hδ0 hδP R A hR hA hP2 hP3
  have hLie :
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g gm g) ≤ Al ^ 2 := by
    simpa only [covariantJetNormSq, Al] using
      hlie gm P htie hδ_le hδ0 hδP R A hR hA hP2 hP3
  have haux := rhs_one_coefficient_sobolev_two_bound (I := I) (M := M)
    g g T 0 hδ hδZ s Ar Al hRic hLie
  have hinside : 0 ≤ 2 * (4 * Ar ^ 2 + Al ^ 2) := by
    positivity
  have hΦ :
      covariantJetNormSq (I := I) (M := M) g 2 Φ ≤ B ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
          2 * (4 * Ar ^ 2 + Al ^ 2) := by
        simpa only [Φ, covariantJetNormSq, Real.sq_sqrt hinside] using haux
      _ ≤ B ^ 2 := by
        simp only [B]
        nlinarith only [mul_nonneg hAr hAl, sq_nonneg Ar, sq_nonneg Al]
  have hW :
      covariantJetNormSq (I := I) (M := M) g 2 W ≤ A ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g T).trans hT3
  have hB : 0 ≤ B :=
    add_nonneg (mul_nonneg (by norm_num) hAr)
      (mul_nonneg (by norm_num) hAl)
  have hBA :
      B * A ≤ (B0 R + B1 R) * X := by
    simp only [B, Ar, Al, B0, B1, X]
    nlinarith only [hBr0 R hR, hBr1 R hR, hBl0 R hR, hBl1 R hR,
      mul_nonneg (hBr0 R hR) hA, mul_nonneg (hBr1 R hR) hA,
      mul_nonneg (hBl0 R hR) hA, mul_nonneg (hBl1 R hR) hA]
  have hBX : 0 ≤ (B0 R + B1 R) * X :=
    mul_nonneg (add_nonneg (hB0 R hR) (hB1 R hR))
      (add_nonneg hA (sq_nonneg A))
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 3 2 Φ W) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 2 W := by
          simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using happ Φ W
    _ ≤ Ca * B ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 W := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΦ hCa)
        (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W)
    _ ≤ Ca * B ^ 2 * A ^ 2 := by
      exact mul_le_mul_of_nonneg_left hW
        (mul_nonneg hCa (sq_nonneg B))
    _ = Ca * (B * A) ^ 2 := by ring
    _ ≤ Ca * ((B0 R + B1 R) * X) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hB hA) hBA 2) hCa
    _ = (D R * X) ^ 2 := by
      simp only [D, mul_pow, hCsq]
      ring

private theorem oneInt_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (operatorFieldApply (I := I) (M := M) g 3 2
            (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g T 0
              (lt_of_le_of_lt hδ_le hδ₀) hδ
              (lt_of_le_of_lt hδ_le hδ₀) hδZ)
            (iteratedCovGrad (I := I) g 0 2 1 T)) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨D, hD, hcoeff⟩ :=
    rhsOne_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨D, hD, ?_⟩
  intro T δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  let S : Set ℝ := metricPerturbationPathDomain δ δ
  let Φ : ℝ → SmoothCcTensor g 3 2 :=
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδ hδZ
  let W : SmoothCcTensor g 0 3 :=
    iteratedCovGrad (I := I) g 0 2 1 T
  let Ψ : ℝ → SmoothCcTensor g 0 2 :=
    fun s => ccOperatorFieldComp (I := I) (M := M) g 0 3 2 (Φ s) W
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hΦ : JointlySmoothCcTensorFamily (I := I) g 3 2 S Φ := by
    have hraw := ricciDeTurckRemainderFirstOrderCoefficient_path_joint
      (I := I) (M := M) g g T 0 hδ hδZ
    rw [JointlySmoothCcTensorFamily] at hraw
    exact hraw
  have hWjoint : JointlySmoothCcTensorFamily (I := I) g 0 3 S (fun _ : ℝ => W) :=
    JointlySmoothCcTensorFamily.const (I := I) g W
  have hΨ : JointlySmoothCcTensorFamily (I := I) g 0 2 S Ψ := by
    simpa only [Ψ] using
      JointlySmoothCcTensorFamily.comp (I := I) (M := M) g hΦ hWjoint
  have hB : 0 ≤ D R * (A + A ^ 2) :=
    mul_nonneg (hD R hR) (add_nonneg hA (sq_nonneg A))
  have hpath := pathIntegralCoeffField_jetL2_le g 0 2 (Finset.range (2 + 1))
    Ψ S metricPerturbationPathDomain_isOpen hSI hΨ
    (fun s hs => by
      simpa only [Ψ, Φ, W, operatorFieldComposition_zero_eq_operatorFieldApply, covariantJetNormSq] using
        hcoeff T hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3 hs)
  have hcomm := pathIntegralCoeffField_comp_right g Φ W S
    metricPerturbationPathDomain_isOpen hSI hΦ
  rw [← hcomm, operatorFieldComposition_zero_eq_operatorFieldApply] at hpath
  simpa only [ricciDeTurckRemainderFirstOrderPathIntegral, S, Φ, W, covariantJetNormSq] using hpath

private theorem lowA1_act_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          ((lowerScaleActionCoefficients (I := I) (M := M) g g T
            (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).firstOrderAction
              (I := I) (M := M) T) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨D0, hD0, hzero⟩ :=
    lowC0_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨D1, hD1, hone⟩ :=
    oneInt_act_tame (I := I) (M := M) hDim g hδ₀0 hδ₀
  let K : ℝ → ℝ := fun R => 2 * (D0 R ^ 2 + D1 R ^ 2)
  let D : ℝ → ℝ := fun R => Real.sqrt (K R)
  have hK : ∀ R : ℝ, 0 ≤ K R := fun R =>
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨D, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  let X : ℝ := A + A ^ 2
  let Y0 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).zeroOrderCoefficient T
  let Y1 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 3 2
      (lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).firstOrderCoefficient
      (iteratedCovGrad (I := I) g 0 2 1 T)
  have hY0 :
      covariantJetNormSq (I := I) (M := M) g 2 Y0 ≤ (D0 R * X) ^ 2 := by
    simpa only [Y0, X] using
      hzero T hT hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  have hY1 :
      covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ (D1 R * X) ^ 2 := by
    simpa only [Y1, lowerScaleActionCoefficients, X] using
      hone T hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  change covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 Y0 +
          covariantJetNormSq (I := I) (M := M) g 2 Y1) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 Y0 Y1
    _ ≤ 2 * ((D0 R * X) ^ 2 + (D1 R * X) ^ 2) := by
      gcongr
    _ = (D R * X) ^ 2 := by
      have hDsq : (D R) ^ 2 = K R := by
        simpa only [D] using Real.sq_sqrt (hK R)
      simp only [mul_pow, hDsq, K]
      ring

private theorem rhsSelf_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1),
      covariantJetNormSq (I := I) (M := M) g 2
          (pathIntegrand (I := I) (M := M) g g T hδ hδZ s) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 := by
  obtain ⟨Kr, hKr, hricci⟩ :=
    ricciGood_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kl, hKl, hlie⟩ :=
    lieCov_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kv, hKv, hvb⟩ :=
    lieCorrectionZeroVB_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ka, hKa, hamix⟩ :=
    lieCorrectionZeroMixedConnection_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kc, hKc, hriem⟩ :=
    lieCorrectionZeroRiem_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  let Krs : ℝ := (-2 : ℝ) ^ 2 * Kr
  let K₂ : ℝ := 2 * (Krs + Kl)
  let K₃ : ℝ := 2 * (K₂ + Kv)
  let K₄ : ℝ := 2 * (K₃ + Ka)
  let K : ℝ := 2 * (K₄ + Kc)
  have hKrs : 0 ≤ Krs := mul_nonneg (sq_nonneg _) hKr
  have hK₂ : 0 ≤ K₂ :=
    mul_nonneg (by norm_num) (add_nonneg hKrs hKl)
  have hK₃ : 0 ≤ K₃ :=
    mul_nonneg (by norm_num) (add_nonneg hK₂ hKv)
  have hK₄ : 0 ≤ K₄ :=
    mul_nonneg (by norm_num) (add_nonneg hK₃ hKa)
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg hK₄ hKc)
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hpow := MetricPathCoefficient.radial_jet_weight_le T 3 hs
  have hPjet : covariantJetNormSq g 3 P ≤ covariantJetNormSq g 3 T :=
    MetricPathCoefficient.radial_jet_le hs le_rfl
  have hRic : H2Poly (I := I) (M := M) g T 3 Kr
      (symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) := by
    refine ⟨hKr, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) ≤
        Kr * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 3 :=
          hricci gm P hP htie hδ_le hδ0 hδP
      _ ≤ Kr * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 3 :=
        mul_le_mul_of_nonneg_left (hpow 3) hKr
  have hRic6 :=
    hp_raise (I := I) (M := M) g T (by omega : 3 ≤ 6) hRic
  have hRicS :=
    hp_smul (I := I) (M := M) g T (-2 : ℝ) hRic6
  have hLie : H2Poly (I := I) (M := M) g T 6 Kl
      (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g gm g -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
          lieDecompositionQ lieDecompositionEps s) :=
    ⟨hKl, hlie T hT hδ_le hδ0 hδ hδZ hs⟩
  have hVB : H2Poly (I := I) (M := M) g T 5 Kv
      (lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) := by
    refine ⟨hKv, ?_⟩
    exact le_trans (hvb gm P hP htie hδ_le hδ0 hδP)
      (mul_le_mul_of_nonneg_left (hpow 5) hKv)
  have hVB6 :=
    hp_raise (I := I) (M := M) g T (by omega : 5 ≤ 6) hVB
  have hAMix : H2Poly (I := I) (M := M) g T 5 Ka
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) := by
    refine ⟨hKa, ?_⟩
    exact le_trans (hamix gm P hP htie hδ_le hδ0 hδP)
      (mul_le_mul_of_nonneg_left (hpow 5) hKa)
  have hAMix6 :=
    hp_raise (I := I) (M := M) g T (by omega : 5 ≤ 6) hAMix
  have hRiem : H2Poly (I := I) (M := M) g T 1 Kc
      (lieCorrectionZeroRiemann (I := I) (M := M) g gm) := by
    refine ⟨hKc, ?_⟩
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g gm) ≤
        Kc * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
          hriem gm P hP htie hδ_le hδ0 hδP
      _ ≤ Kc * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hPjet) hKc
      _ = Kc * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 1 := by
        rw [pow_one]
  have hRiem6 :=
    hp_raise (I := I) (M := M) g T (by omega : 1 ≤ 6) hRiem
  have h12 := hp_add (I := I) (M := M) g T hRicS hLie
  have h123 := hp_add (I := I) (M := M) g T h12 hVB6
  have h1234 := hp_add (I := I) (M := M) g T h123 hAMix6
  have h12345 := hp_add (I := I) (M := M) g T h1234 hRiem6
  rw [selfBase_decomp (I := I) (M := M)
    g T hT hδ_lt hδ hδZ hs]
  simpa only [gm, P, Krs, K₂, K₃, K₄, K] using h12345.2

private theorem selfInt_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (selfLowInt (I := I) (M := M) g g T
            (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 := by
  obtain ⟨K, hK, hcoeff⟩ :=
    rhsSelf_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  let X : ℝ :=
    K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hpath := pathIntegralCoeffField_jetL2_le g 2 2 (Finset.range (2 + 1))
    (pathIntegrand (I := I) (M := M) g g T hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen hSI
    (selfLow_joint (I := I) (M := M) g g T hδ hδZ)
    (B := X) (fun s hs => by
      simpa only [covariantJetNormSq, X] using
        hcoeff T hT hδ_le hδ0 hδ hδZ hs)
  simpa only [selfLowInt, covariantJetNormSq, X] using hpath

private theorem lowC0_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lowerScaleActionCoefficients (I := I) (M := M) g g T
            (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).zeroOrderCoefficient ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 := by
  obtain ⟨Ki, hKi, hint⟩ :=
    selfInt_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  let F : SmoothCcTensor g 2 2 :=
    metricPrincipalDefectCurvCoeff (I := I) g g
  let Kf : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F
  let K : ℝ := 2 * (Ki + Kf)
  have hKf : 0 ≤ Kf :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg hKi hKf)
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  have hInt : H2Poly (I := I) (M := M) g T 6 Ki
      (selfLowInt (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ) :=
    ⟨hKi, hint T hT hδ_le hδ0 hδ hδZ⟩
  have hFixed0 := hp_const (I := I) (M := M) g T F
  have hFixed :=
    hp_raise (I := I) (M := M) g T (by omega : 0 ≤ 6) hFixed0
  have hsum := hp_add (I := I) (M := M) g T hInt hFixed
  simpa only [lowerScaleActionCoefficients, F, Kf, K] using hsum.2

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hp_weaken
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    {r s n : ℕ} {A B : ℝ} {S : SmoothCcTensor g r s}
    (hAB : A ≤ B)
    (hS : H2Poly (I := I) (M := M) g P n A S) :
    H2Poly (I := I) (M := M) g P n B S := by
  have hX : 0 ≤
      (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ n :=
    pow_nonneg (by
      linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g P]) n
  exact ⟨le_trans hS.1 hAB,
    hS.2.trans (mul_le_mul_of_nonneg_right hAB hX)⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem raise1_l2_sq
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 3) (q : ℕ) :
    ‖iteratedCovGrad (I := I) g 1 2 q
        (cometricRaiseSlot0Field (I := I) (M := M) g 1 W)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g 0 3 q W‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
    (I := I) (M := M) g 1 W q x

omit [NeZero (Module.finrank ℝ E)] in
private theorem raise1_jet
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 3) (m : ℕ) :
    covariantJetNormSq (I := I) (M := M) g m
        (cometricRaiseSlot0Field (I := I) (M := M) g 1 W) =
      covariantJetNormSq (I := I) (M := M) g m W := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  exact raise1_l2_sq (I := I) (M := M) g W q

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem traceHess_eq
    (g g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g g₁ =
      reindexedPureTrace g g₁ 2
        traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceHessianCoeff_toSection, reindexedPureTrace,
    reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, pureTrace_toSection,
    traceHessianFib, ContinuousLinearMap.comp_apply,
    domDomCongrFib_apply]

private theorem lieTrace_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ)
        (σ : Equiv.Perm (Fin 4)),
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieTraceCoeff (I := I) (M := M) g g₁ σ) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  obtain ⟨K, hK, htrace⟩ :=
    trace_h2_rf (I := I) (M := M) 2 g hδ₀0 hδ₀
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ σ
  have h23 := covariantJetNormSq_mono (I := I) (M := M) g
    (by omega : 2 ≤ 3) P
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieTraceCoeff (I := I) (M := M) g g₁ σ) =
      covariantJetNormSq (I := I) (M := M) g 2
        (traceHessianCoeff (I := I) (M := M) g g₁) := by
          unfold covariantJetNormSq
          apply Finset.sum_congr rfl
          intro q _
          exact lieFirstOrder_normSq_iteratedCovGrad_dLTC_eq
            (I := I) (M := M) g g₁ σ q
    _ = covariantJetNormSq (I := I) (M := M) g 2
        (reindexedPureTrace g g₁ 2
          traceHessianSlotPerm) := by
      rw [traceHess_eq (I := I) (M := M) g g₁]
    _ ≤ K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) :=
      htrace g₁ P hP htie hδ_le hδ0 hδ traceHessianSlotPerm
    _ ≤ K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h23) hK

omit [NeZero (Module.finrank ℝ E)] in
private theorem liePiece_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
        (Ψ : SmoothCcTensor g 1 2)
        {n m : ℕ} {A B : ℝ},
      H2Poly (I := I) (M := M) g P n A
          (deTurckLieTraceCoeff (I := I) (M := M) g g₁ σ) →
      H2Poly (I := I) (M := M) g P m B Ψ →
      H2Poly (I := I) (M := M) g P (n + m)
        (C * A * ((Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * B)))
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g g₁ σ ρ Ψ) := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  refine ⟨C, hC, ?_⟩
  intro g₁ P σ ρ Ψ n m A B hTrace hΨ
  have hSlot := hp_slot g P 2 hΨ
  have hApp :=
    hp_app_of (I := I) (M := M) g P C hC
      (happ
        (deTurckLieTraceCoeff (I := I) (M := M) g g₁ σ)
        (slotExtendIter (I := I) (M := M) g 1 2 2 Ψ))
      hTrace hSlot
  have hReindex :=
    hp_reindex (I := I) (M := M) g P ρ hApp
  simpa only [deTurckLieTraceCoeffPiece, slotExtendIter, Nat.reduceAdd, pow_two, mul_assoc] using hReindex

private def r1o0312 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

private def r1o0213 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

private def r1o2301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def r1o1302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def r1o1203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def r1i102 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def r1i120 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem permApp_eq_rs
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    ccOperatorFieldComp (I := I) (M := M) g r s s
        (permCoeff (I := I) (M := M) g σ) S =
      rsDomDomCongrSection (I := I) (M := M) g r s σ S := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  rw [operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply,
    rsDomDomCongrSection_toSection]
  change Tensor0SSpace.toModel
      (slotPermCLM (I := I) σ x
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          S.toSection x) D)) =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        tensorRSDomDomCongr σ (S.toSection x)) D)
  rw [slotPermCLM_apply, Tensor0SSpace.toModel_ofModel,
    toModel_rsDomDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem linearizedRicciConnectionDifferenceOrderOne_split
    (g g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g g₁ =
      -(reindexCoefficientInputSlots (I := I) (M := M) g 3 4
          (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o0312
            (connectionDifferenceContravariantInsertionField (I := I) g g₁)) r1i102
        + reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o0213
              (connectionDifferenceContravariantInsertionField (I := I) g g₁)) r1i120
        + rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o2301
            (connectionDifferenceContravariantInsertionField (I := I) g g₁)
        + reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o1302
              (connectionDifferenceContravariantInsertionField (I := I) g g₁)) r1i102
        + reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o1203
              (connectionDifferenceContravariantInsertionField (I := I) g g₁)) r1i120) := by
  rw [← permApp_eq_rs (I := I) (M := M) g r1o0312,
    ← permApp_eq_rs (I := I) (M := M) g r1o0213,
    ← permApp_eq_rs (I := I) (M := M) g r1o2301,
    ← permApp_eq_rs (I := I) (M := M) g r1o1302,
    ← permApp_eq_rs (I := I) (M := M) g r1o1203]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

private theorem ricciKer_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      H2Poly (I := I) (M := M) g P 1 K
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g g₁) := by
  obtain ⟨Kc, hKc, hconn⟩ :=
    conn_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let Ko : ℝ := fr ^ 2 * Kc
  let K : ℝ := 46 * Ko
  have hKo : 0 ≤ Ko := mul_nonneg (sq_nonneg _) hKc
  have hK : 0 ≤ K := mul_nonneg (by norm_num) hKo
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hc :
      H2Poly (I := I) (M := M) g P 1 Kc
        (connectionDifferenceSection (I := I) g₁ g) := by
    refine ⟨hKc, ?_⟩
    simpa only [pow_one] using
      hconn g₁ P hP htie hδ_le hδ0 hδ
  have ho :
      H2Poly (I := I) (M := M) g P 1 Ko
        (connectionDifferenceContravariantInsertionField (I := I) g g₁) := by
    have hs := hp_slot g P 2 hc
    have hr := hp_reindex (I := I) (M := M) g P
      connectionDifferenceContrInsertionReindexPerm hs
    rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two]
    change H2Poly (I := I) (M := M) g P 1 Ko
      (reindexCoefficientInputSlots (I := I) (M := M) g 3 (2 + 2)
        (slotExtendIter (I := I) (M := M) g 1 2 2
          (connectionDifferenceSection (I := I) g₁ g))
        connectionDifferenceContrInsertionReindexPerm)
    simpa only [Ko, fr, mul_assoc] using hr
  let O : SmoothCcTensor g 3 4 :=
    connectionDifferenceContravariantInsertionField (I := I) g g₁
  let A0 : SmoothCcTensor g 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 3 4
      (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o0312 O) r1i102
  let A1 : SmoothCcTensor g 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 3 4
      (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o0213 O) r1i120
  let A2 : SmoothCcTensor g 3 4 :=
    rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o2301 O
  let A3 : SmoothCcTensor g 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 3 4
      (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o1302 O) r1i102
  let A4 : SmoothCcTensor g 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 3 4
      (rsDomDomCongrSection (I := I) (M := M) g 3 4 r1o1203 O) r1i120
  have h0 : covariantJetNormSq (I := I) (M := M) g 2 A0 =
      covariantJetNormSq (I := I) (M := M) g 2 O := by
    simp only [A0, covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_rsDomDomCongrSection]
  have h1 : covariantJetNormSq (I := I) (M := M) g 2 A1 =
      covariantJetNormSq (I := I) (M := M) g 2 O := by
    simp only [A1, covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_rsDomDomCongrSection]
  have h2 : covariantJetNormSq (I := I) (M := M) g 2 A2 =
      covariantJetNormSq (I := I) (M := M) g 2 O := by
    simp only [A2, covariantJetNormSq_rsDomDomCongrSection]
  have h3 : covariantJetNormSq (I := I) (M := M) g 2 A3 =
      covariantJetNormSq (I := I) (M := M) g 2 O := by
    simp only [A3, covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_rsDomDomCongrSection]
  have h4 : covariantJetNormSq (I := I) (M := M) g 2 A4 =
      covariantJetNormSq (I := I) (M := M) g 2 O := by
    simp only [A4, covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_rsDomDomCongrSection]
  have h01raw := covariantJetNormSq_add_le (I := I) (M := M) g 2 A0 A1
  have h01 : covariantJetNormSq (I := I) (M := M) g 2 (A0 + A1) ≤
      4 * covariantJetNormSq (I := I) (M := M) g 2 O := by
    rw [h0, h1] at h01raw
    linarith
  have h012raw := covariantJetNormSq_add_le (I := I) (M := M) g 2 (A0 + A1) A2
  have h012 : covariantJetNormSq (I := I) (M := M) g 2 (A0 + A1 + A2) ≤
      10 * covariantJetNormSq (I := I) (M := M) g 2 O := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (A0 + A1) +
          covariantJetNormSq (I := I) (M := M) g 2 A2) := h012raw
      _ ≤ 2 * (4 * covariantJetNormSq (I := I) (M := M) g 2 O +
          covariantJetNormSq (I := I) (M := M) g 2 O) :=
        mul_le_mul_of_nonneg_left
          (add_le_add h01 (le_of_eq h2)) (by norm_num)
      _ = _ := by ring
  have h0123raw := covariantJetNormSq_add_le (I := I) (M := M) g 2
    (A0 + A1 + A2) A3
  have h0123 : covariantJetNormSq (I := I) (M := M) g 2
      (A0 + A1 + A2 + A3) ≤
      22 * covariantJetNormSq (I := I) (M := M) g 2 O := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 (A0 + A1 + A2) +
          covariantJetNormSq (I := I) (M := M) g 2 A3) := h0123raw
      _ ≤ 2 * (10 * covariantJetNormSq (I := I) (M := M) g 2 O +
          covariantJetNormSq (I := I) (M := M) g 2 O) :=
        mul_le_mul_of_nonneg_left
          (add_le_add h012 (le_of_eq h3)) (by norm_num)
      _ = _ := by ring
  have h01234raw := covariantJetNormSq_add_le (I := I) (M := M) g 2
    (A0 + A1 + A2 + A3) A4
  have h01234 : covariantJetNormSq (I := I) (M := M) g 2
      (A0 + A1 + A2 + A3 + A4) ≤
      46 * covariantJetNormSq (I := I) (M := M) g 2 O := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2
          (A0 + A1 + A2 + A3) +
          covariantJetNormSq (I := I) (M := M) g 2 A4) := h01234raw
      _ ≤ 2 * (22 * covariantJetNormSq (I := I) (M := M) g 2 O +
          covariantJetNormSq (I := I) (M := M) g 2 O) :=
        mul_le_mul_of_nonneg_left
          (add_le_add h0123 (le_of_eq h4)) (by norm_num)
      _ = _ := by ring
  have hneg (S : SmoothCcTensor g 3 4) :
      covariantJetNormSq (I := I) (M := M) g 2 (-S) =
        covariantJetNormSq (I := I) (M := M) g 2 S := by
    rw [show -S = (-1 : ℝ) • S by simp]
    rw [covariantJetNormSq_smul]
    norm_num
  rw [linearizedRicciConnectionDifferenceOrderOne_split (I := I) (M := M) g g₁]
  refine ⟨hK, ?_⟩
  rw [hneg]
  change covariantJetNormSq (I := I) (M := M) g 2
      (A0 + A1 + A2 + A3 + A4) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (A0 + A1 + A2 + A3 + A4) ≤
        46 * covariantJetNormSq (I := I) (M := M) g 2 O := h01234
    _ ≤ 46 * (Ko *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 P)) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [O, pow_one] using ho.2) (by norm_num)
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) ^ 1 := by
      simp only [K, pow_one]
      ring

private theorem ricciOne_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      H2Poly (I := I) (M := M) g P 2 K
        (linearizedRicciConnectionDifferenceOrder1CoeffField
          (I := I) (M := M) g g₁) := by
  obtain ⟨Kt, hKt, htrace⟩ :=
    fourtrace_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kk, hKk, hker⟩ :=
    ricciKer_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let K : ℝ := C * Kt * Kk
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC hKt) hKk
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have ht :
      H2Poly (I := I) (M := M) g P 1 Kt
        (ricciCometricFourTraceCastG0 (I := I) g g₁) := by
    refine ⟨hKt, ?_⟩
    have h23 := covariantJetNormSq_mono (I := I) (M := M) g
      (by omega : 2 ≤ 3) P
    simpa only [pow_one] using
      (htrace g₁ P hP htie hδ_le hδ0 hδ).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h23) hKt)
  have hk := hker g₁ P hP htie hδ_le hδ0 hδ
  have hout :=
    hp_app_of (I := I) (M := M) g P C hC
      (happ
        (ricciCometricFourTraceCastG0 (I := I) g g₁)
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g g₁))
      ht hk
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (I := I) (M := M) g g₁]
  simpa only [K, Nat.reduceAdd] using hout

private theorem lieBackground_h2_rf
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      H2Poly (I := I) (M := M) g P 1 K
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g g₁ g) := by
  obtain ⟨Kc, hKc, hconn⟩ :=
    conn_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  let F : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundConnectionDifference g g g
  let Kf : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F
  let K : ℝ := 2 * (Kc + Kf)
  have hKf : 0 ≤ Kf := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (add_nonneg hKc hKf)
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hc :
      H2Poly (I := I) (M := M) g P 1 Kc
        (connectionDifferenceSection (I := I) g₁ g) := by
    refine ⟨hKc, ?_⟩
    simpa only [pow_one] using
      hconn g₁ P hP htie hδ_le hδ0 hδ
  have hf0 :
      H2Poly (I := I) (M := M) g P 0 Kf F := by
    simpa only [Kf] using hp_const (I := I) (M := M) g P F
  have hf := hp_raise (I := I) (M := M) g P
    (by omega : 0 ≤ 1) hf0
  have hout := hp_add (I := I) (M := M) g P hc hf
  rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g g₁ g]
  simpa only [K, F] using hout

private theorem liePsi_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      H2Poly (I := I) (M := M) g P 2 K
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g g₁ g) := by
  obtain ⟨Km, hKm, hmcd⟩ :=
    mcd_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ks, hKs, hsharp⟩ :=
    sharp_h3_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 1 1 2
  let K : ℝ := C * Km * Ks
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC hKm) hKs
  refine ⟨K, hK, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hm :
      H2Poly (I := I) (M := M) g P 1 Km
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g g₁ g) := by
    refine ⟨hKm, ?_⟩
    simpa only [pow_one] using
      hmcd g₁ P hP htie hδ_le hδ0 hδ
  rw [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
    (I := I) (M := M) g g₁ g] at hm
  have hk0 := hp_smul (I := I) (M := M) g P (-1) hm
  have hk :
      H2Poly (I := I) (M := M) g P 1 Km
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g g₁ g) := by
    simpa only [neg_one_sq, one_mul, neg_one_smul, neg_neg] using hk0
  have hp :=
    hp_domperm (I := I) (M := M) g P lieFirstOrderRhoSlot0 hk
  have hr :
      H2Poly (I := I) (M := M) g P 1 Km
        (cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g lieFirstOrderRhoSlot0
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g g₁ g))) := by
    refine ⟨hKm, ?_⟩
    rw [raise1_jet (I := I) (M := M)]
    exact hp.2
  have hs :
      H2Poly (I := I) (M := M) g P 1 Ks
        (sharpFlatEndoCc (I := I) g g₁) := by
    refine ⟨hKs, ?_⟩
    simpa only [pow_one] using
      (covariantJetNormSq_mono (I := I) (M := M) g
        (by omega : 2 ≤ 3) (sharpFlatEndoCc (I := I) g g₁)).trans
          (hsharp g₁ P hP htie hδ_le hδ0 hδ)
  have hout :=
    hp_app_of (I := I) (M := M) g P C hC
      (happ
        (cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g lieFirstOrderRhoSlot0
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g g₁ g)))
        (sharpFlatEndoCc (I := I) g g₁))
      hr hs
  simpa only [deTurckLieFirstOrderBackgroundCoefficient, lieFirstOrderRhoSlot0, K, Nat.reduceAdd] using hout

private theorem lieOne_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          g₁.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      H2Poly (I := I) (M := M) g P 3 K
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g g₁ g) := by
  obtain ⟨Kt, hKt, htrace⟩ :=
    lieTrace_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kc, hKc, hconn⟩ :=
    conn_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Kp, hKp, hpsi⟩ :=
    liePsi_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kg, hKg, hbg⟩ :=
    lieBackground_h2_rf (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC, hpiece⟩ :=
    liePiece_h2 (I := I) (M := M) hDim g
  let fr : ℝ := Module.finrank ℝ E
  let Kpc : ℝ := C * Kt * (fr * (fr * Kc))
  let Kpp : ℝ := C * Kt * (fr * (fr * Kp))
  let Kpg : ℝ := C * Kt * (fr * (fr * Kg))
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hKpc : 0 ≤ Kpc :=
    mul_nonneg (mul_nonneg hC hKt)
      (mul_nonneg hfr (mul_nonneg hfr hKc))
  have hKpp : 0 ≤ Kpp :=
    mul_nonneg (mul_nonneg hC hKt)
      (mul_nonneg hfr (mul_nonneg hfr hKp))
  have hKpg : 0 ≤ Kpg :=
    mul_nonneg (mul_nonneg hC hKt)
      (mul_nonneg hfr (mul_nonneg hfr hKg))
  let K := (11 * Real.sqrt Kpc + 2 * Real.sqrt Kpp + Real.sqrt Kpg) ^ 2
  refine ⟨K, sq_nonneg _, ?_⟩
  intro g₁ P hP htie δ hδ_le hδ0 hδ
  have hTrace : ∀ σ : Equiv.Perm (Fin 4),
      H2Poly (I := I) (M := M) g P 1 Kt
        (deTurckLieTraceCoeff (I := I) (M := M) g g₁ σ) := by
    intro σ
    refine ⟨hKt, ?_⟩
    simpa only [pow_one] using
      htrace g₁ P hP htie hδ_le hδ0 hδ σ
  have hConn :
      H2Poly (I := I) (M := M) g P 1 Kc
        (connectionDifferenceSection (I := I) g₁ g) := by
    refine ⟨hKc, ?_⟩
    simpa only [pow_one] using
      hconn g₁ P hP htie hδ_le hδ0 hδ
  have hPsi :=
    hpsi g₁ P hP htie hδ_le hδ0 hδ
  have hBackground :=
    hbg g₁ P hP htie hδ_le hδ0 hδ
  have hPc : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      H2Poly (I := I) (M := M) g P 3 Kpc
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g g₁ σ ρ
          (connectionDifferenceSection (I := I) g₁ g)) := by
    intro σ ρ
    have hraw := hpiece g₁ P σ ρ
      (connectionDifferenceSection (I := I) g₁ g) (hTrace σ) hConn
    have hout := hp_raise (I := I) (M := M) g P
      (by omega : 1 + 1 ≤ 3) hraw
    simpa only [Kpc, fr, Nat.reduceAdd] using hout
  have hPp : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      H2Poly (I := I) (M := M) g P 3 Kpp
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g g₁ σ ρ
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g g₁ g)) := by
    intro σ ρ
    have hout := hpiece g₁ P σ ρ
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g g₁ g) (hTrace σ) hPsi
    simpa only [Kpp, fr, Nat.reduceAdd] using hout
  have hPg : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      H2Poly (I := I) (M := M) g P 3 Kpg
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g g₁ σ ρ
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g g₁ g)) := by
    intro σ ρ
    have hraw := hpiece g₁ P σ ρ
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g g₁ g)
      (hTrace σ) hBackground
    have hout := hp_raise (I := I) (M := M) g P
      (by omega : 1 + 1 ≤ 3) hraw
    simpa only [Kpg, fr, Nat.reduceAdd] using hout
  let W := (1 + covariantJetNormSq g 3 P) ^ 3
  have hW : 0 ≤ W := pow_nonneg (add_nonneg zero_le_one (covariantJetNormSq_nonneg g P)) _
  have hs (A : ℝ) : 0 ≤ Real.sqrt A * Real.sqrt W :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have lift {A : ℝ} {Z : SmoothCcTensor g 3 2} (h : H2Poly g P 3 A Z) :
      covariantJetNormSq g 2 Z ≤ (Real.sqrt A * Real.sqrt W) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h.1, Real.sq_sqrt hW]
    exact h.2
  have h := deTurckLieFirstOrderCoeff_jet_le (ι := Unit) g (fun _ => g₁) (fun _ => g)
    2 (Pi.evalAddMonoidHom _ ()) (hs Kpc) (hs Kpp) (hs Kpg)
    (fun σ ρ => lift (hPc σ ρ)) (fun σ => lift (hPp σ (Equiv.refl _)))
    (lift (hPg lieFirstOrderSigmaC lieFirstOrderRhoSlot0))
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, mul_pow, Real.sq_sqrt hW] at h
  exact ⟨sq_nonneg _, h⟩

private theorem rhsOne_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδ hδZ s) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 3 := by
  obtain ⟨Kr, hKr, hricci⟩ :=
    ricciOne_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Kl, hKl, hlie⟩ :=
    lieOne_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  let Krs : ℝ := (-2 : ℝ) ^ 2 * Kr
  let K : ℝ := 2 * (Krs + Kl)
  have hKrs : 0 ≤ Krs := mul_nonneg (sq_nonneg _) hKr
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (add_nonneg hKrs hKl)
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ s hs
  let P : SmoothCcTensor g 0 2 := s • T
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδ hδZ s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
  have hpow := MetricPathCoefficient.radial_jet_weight_le T 3 hs
  have hRic0 :=
    hricci gm P hP htie hδ_le hδ0 hδP
  have hRic : H2Poly (I := I) (M := M) g T 2 Kr
      (linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gm) := by
    refine ⟨hKr, hRic0.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hpow 2) hKr
  have hRic3 :=
    hp_raise (I := I) (M := M) g T (by omega : 2 ≤ 3) hRic
  have hRicS :=
    hp_smul (I := I) (M := M) g T (-2 : ℝ) hRic3
  have hLie0 :=
    hlie gm P hP htie hδ_le hδ0 hδP
  have hLie : H2Poly (I := I) (M := M) g T 3 Kl
      (deTurckLieFirstOrderCoeff (I := I) (M := M) g gm g) := by
    refine ⟨hKl, hLie0.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hpow 3) hKl
  have hout := hp_add (I := I) (M := M) g T hRicS hLie
  simpa only [ricciDeTurckRemainderFirstOrderCoefficient, linearizedRicciConnectionDifferenceOrder1Coeff,
    gm, Krs, K] using hout.2

private theorem oneInt_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g T 0
            (lt_of_le_of_lt hδ_le hδ₀) hδ
            (lt_of_le_of_lt hδ_le hδ₀) hδZ) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 3 := by
  obtain ⟨K, hK, hcoeff⟩ :=
    rhsOne_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  let X : ℝ :=
    K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 3
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hpath := pathIntegralCoeffField_jetL2_le g 3 2 (Finset.range (2 + 1))
    (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδ hδZ)
    (metricPerturbationPathDomain δ δ)
    metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g T 0 hδ hδZ)
    (B := X) (fun s hs => by
      simpa only [covariantJetNormSq, X] using
        hcoeff T hT hδ_le hδ0 hδ hδZ hs)
  simpa only [ricciDeTurckRemainderFirstOrderPathIntegral, covariantJetNormSq, X] using hpath

private theorem lowC1_h2_rf
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (lowerScaleActionCoefficients (I := I) (M := M) g g T
            (lt_of_le_of_lt hδ_le hδ₀) hδ hδZ).firstOrderCoefficient ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 3 := by
  obtain ⟨K, hK, hint⟩ :=
    oneInt_h2_rf (I := I) (M := M) hDim g hδ₀0 hδ₀
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  simpa only [lowerScaleActionCoefficients] using
    hint T hT hδ_le hδ0 hδ hδZ

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem grad_jet1
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (W : SmoothCcTensor g 0 s) :
    covariantJetNormSq (I := I) (M := M) g 1
        (iteratedCovGrad (I := I) g 0 s 1 W) ≤
      covariantJetNormSq (I := I) (M := M) g 2 W := by
  exact DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_covGrad_le (I := I) (M := M) g 1 W

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem exists_lowerScaleFirstOrderAction_thirdToSecondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : LowerScaleActionCoefficients g) (W : SmoothCcTensor g 0 2)
        (B D : ℝ), 0 ≤ B → 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
            covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ B ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 W ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (A.firstOrderAction (I := I) (M := M) W) ≤ (C * B * D) ^ 2 := by
  obtain ⟨C0, hC0, happ0⟩ :=
    DifferentialGeometry.Analysis.Spectral.operator_field_composition_h2_h2_to_h2_bound hDim g 0 2 2
  obtain ⟨C1, hC1, happ1⟩ :=
    DifferentialGeometry.Analysis.Spectral.operator_field_composition_h2_h2_to_h2_bound hDim g 0 3 2
  let C : ℝ := 2 * (C0 + C1)
  refine ⟨C, mul_nonneg (by norm_num) (add_nonneg hC0 hC1), ?_⟩
  intro A W B D hB hD hA hW
  have hA0 : covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient ≤ B ^ 2 := by
    nlinarith only [hA, covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A.firstOrderCoefficient]
  have hA1 : covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ B ^ 2 := by
    nlinarith only [hA, covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A.zeroOrderCoefficient]
  have hW2 : covariantJetNormSq (I := I) (M := M) g 2 W ≤ D ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) W).trans hW
  have hGW : covariantJetNormSq (I := I) (M := M) g 2
      (iteratedCovGrad (I := I) g 0 2 1 W) ≤ D ^ 2 :=
    (covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g W).trans hW
  have hY0 : covariantJetNormSq (I := I) (M := M) g 2
      (operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient W) ≤
        (C0 * B * D) ^ 2 := by
    exact happ0 _ _ B D hB hD hA0 hW2
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2
      (operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
        (iteratedCovGrad (I := I) g 0 2 1 W)) ≤
        (C1 * B * D) ^ 2 := by
    exact happ1 _ _ B D hB hD hA1 hGW
  have hcoef :
      2 * (C0 ^ 2 + C1 ^ 2) ≤ (2 * (C0 + C1)) ^ 2 := by
    nlinarith only [mul_nonneg hC0 hC1]
  rw [LowerScaleActionCoefficients.firstOrderAction]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient W +
          operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
            (iteratedCovGrad (I := I) g 0 2 1 W)) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2
            (operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient W) +
          covariantJetNormSq (I := I) (M := M) g 2
            (operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
              (iteratedCovGrad (I := I) g 0 2 1 W))) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * ((C0 * B * D) ^ 2 + (C1 * B * D) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hY0 hY1) (by norm_num)
    _ = (2 * (C0 ^ 2 + C1 ^ 2)) * (B * D) ^ 2 := by ring
    _ ≤ (2 * (C0 + C1)) ^ 2 * (B * D) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = (C * B * D) ^ 2 := by simp only [C]; ring

theorem exists_lowerScaleFirstOrderAction_secondToFirstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : LowerScaleActionCoefficients g) (W : SmoothCcTensor g 0 2)
        (B D : ℝ), 0 ≤ B → 0 ≤ D →
        covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
            covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ B ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ D ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 1
            (A.firstOrderAction (I := I) (M := M) W) ≤ (C * B * D) ^ 2 := by
  obtain ⟨C0, hC0, happ0⟩ :=
    operator_field_composition_h2_h1_to_h1_bound (I := I) (M := M) hDim g 0 2 2
  obtain ⟨C1, hC1, happ1⟩ :=
    operator_field_composition_h2_h1_to_h1_bound (I := I) (M := M) hDim g 0 3 2
  let C : ℝ := 2 * (C0 + C1)
  refine ⟨C, mul_nonneg (by norm_num) (add_nonneg hC0 hC1), ?_⟩
  intro A W B D hB hD hA hW
  have hA0 : covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient ≤ B ^ 2 := by
    nlinarith only [hA, covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A.firstOrderCoefficient]
  have hA1 : covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ B ^ 2 := by
    nlinarith only [hA, covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A.zeroOrderCoefficient]
  have hW1 : covariantJetNormSq (I := I) (M := M) g 1 W ≤ D ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 1 ≤ 2) W).trans hW
  have hGW : covariantJetNormSq (I := I) (M := M) g 1
      (iteratedCovGrad (I := I) g 0 2 1 W) ≤ D ^ 2 :=
    (grad_jet1 (I := I) (M := M) g W).trans hW
  let Y0 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient W
  let Y1 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
      (iteratedCovGrad (I := I) g 0 2 1 W)
  have hY0norm :
      ‖(⟨Y0⟩ : SmoothCcTensorH1 g 0 2)‖ ≤ C0 * B * D := by
    simpa only [Y0, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ0 A.zeroOrderCoefficient W B D hB hD
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hA0)
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hW1)
  have hY1norm :
      ‖(⟨Y1⟩ : SmoothCcTensorH1 g 0 2)‖ ≤ C1 * B * D := by
    simpa only [Y1, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ1 A.firstOrderCoefficient (iteratedCovGrad (I := I) g 0 2 1 W)
        B D hB hD
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hA1)
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hGW)
  have hY0 : covariantJetNormSq (I := I) (M := M) g 1 Y0 ≤
      (C0 * B * D) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (norm_nonneg (⟨Y0⟩ : SmoothCcTensorH1 g 0 2)) hY0norm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 2 Y0] at hsq
    simpa only [covariantJetNormSq, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      iteratedCovGrad_zero, iteratedCovGrad_succ] using hsq
  have hY1 : covariantJetNormSq (I := I) (M := M) g 1 Y1 ≤
      (C1 * B * D) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (norm_nonneg (⟨Y1⟩ : SmoothCcTensorH1 g 0 2)) hY1norm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 2 Y1] at hsq
    simpa only [covariantJetNormSq, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      iteratedCovGrad_zero, iteratedCovGrad_succ] using hsq
  have hcoef :
      2 * (C0 ^ 2 + C1 ^ 2) ≤ (2 * (C0 + C1)) ^ 2 := by
    nlinarith only [mul_nonneg hC0 hC1]
  change covariantJetNormSq (I := I) (M := M) g 1 (Y0 + Y1) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 1 (Y0 + Y1) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 1 Y0 +
          covariantJetNormSq (I := I) (M := M) g 1 Y1) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 1 Y0 Y1
    _ ≤ 2 * ((C0 * B * D) ^ 2 + (C1 * B * D) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hY0 hY1) (by norm_num)
    _ = (2 * (C0 ^ 2 + C1 ^ 2)) * (B * D) ^ 2 := by ring
    _ ≤ (2 * (C0 + C1)) ^ 2 * (B * D) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = (C * B * D) ^ 2 := by simp only [C]; ring

theorem exists_lowerScaleSecondOrderCoefficient_smallPerturbation_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ (1 : ℝ) / 3) (hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
      let A := lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            (A.secondOrderCoefficient.toSection x) ≤ (C * R) ^ 2) ∧
        covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient ≤ (C * R) ^ 2 := by
  obtain ⟨ρp, Cp, hρp, hCp, hphi⟩ :=
    phi_dev_h2 (I := I) (M := M) hDim g
  obtain ⟨Chs, hChs, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  obtain ⟨Cl, hCl, hlie⟩ :=
    lieSecondOrderExpansion_sobolev_two_bound (I := I) (M := M) hDim g
  obtain ⟨Cr, hCr, hricci⟩ :=
    ricciTop_h2 (I := I) (M := M) hDim g
  obtain ⟨Cpt, hCpt, hpoint⟩ :=
    jet2_fiber (I := I) (M := M) hDim g 4 2
  let ρj : ℝ := 1 / (Chs + 1)
  let ρ : ℝ := min ρp ρj
  let Bl : ℝ := Cl * Chs
  let Br : ℝ := 2 * Cr * Chs
  let Z : ℝ := 4 * Bl ^ 2 + 4 * Cp ^ 2 + 2 * Br ^ 2
  let B : ℝ := Real.sqrt Z
  let C : ℝ := (Cpt + 1) * B
  have hρj : 0 < ρj := by
    dsimp only [ρj]
    positivity
  have hρ : 0 < ρ := by
    exact lt_min hρp hρj
  have hBl : 0 ≤ Bl := mul_nonneg hCl hChs
  have hBr : 0 ≤ Br :=
    mul_nonneg (mul_nonneg (by norm_num) hCr) hChs
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 ≤ C :=
    mul_nonneg (by linarith) hB
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R hR0 hRρ hTHs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hRphi : R ≤ ρp :=
    hRρ.trans (min_le_left ρp ρj)
  have hRj : R ≤ ρj :=
    hRρ.trans (min_le_right ρp ρj)
  let A0 : ℝ := Chs * R
  have hA0 : 0 ≤ A0 := mul_nonneg hChs hR0
  have hA1 : A0 ≤ 1 := by
    have hden : 0 < Chs + 1 := by linarith
    have hfrac : Chs / (Chs + 1) < (1 : ℝ) :=
      (div_lt_one hden).2 (by linarith)
    calc
      A0 ≤ Chs * (1 / (Chs + 1)) :=
        mul_le_mul_of_nonneg_left hRj hChs
      _ = Chs / (Chs + 1) := by ring
      _ ≤ 1 := le_of_lt hfrac
  have hT2 :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ A0 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
          (Chs *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Chs * R) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hChs (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs hChs) 2
      _ = A0 ^ 2 := by rfl
  let Φ : ℝ → SmoothCcTensor g 4 2 :=
    rhsDecompositionTop (I := I) (M := M) g T hδ hδZ
  let Ψ : ℝ → SmoothCcTensor g 4 2 :=
    ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδ hδZ
  let K : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain δ δ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hzeroHs :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (0 : SmoothCcTensor g 0 2)‖ ≤ R := by
    have hz :
        ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (0 : SmoothCcTensor g 0 2) = 0 := by
      rw [show (0 : SmoothCcTensor g 0 2) =
          (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
        ccTensorToHs_smul, zero_smul]
    rw [hz, norm_zero]
    exact hR0
  have hkernel : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 2 (Φ s + Ψ s - K) ≤
        (B * R) ^ 2 := by
    intro s hs
    let P : SmoothCcTensor g 0 2 := s • T
    let gm : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g T 0 hδ hδZ s
    obtain ⟨hP, htie, hδP⟩ := MetricPathCoefficient.radial_geometry g T hT hδ_lt hδ hδZ hs
    have hP2 : covariantJetNormSq g 2 P ≤ 1 :=
      (MetricPathCoefficient.radial_jet_le hs hT2).trans
        (by simpa using pow_le_pow_left₀ hA0 hA1 2)
    have hL0 :=
      hlie T hT hδ_le hδ0 hδ hδZ A0 hA0 hA1 hT2 hs
    have hL :
        covariantJetNormSq (I := I) (M := M) g 2
            (lieDecomposition2 (I := I) (M := M) g T hδ hδZ s) ≤
          (Bl * R) ^ 2 := by
      simpa only [Bl, A0, mul_assoc] using hL0
    have hP0 :=
      hphi T (0 : SmoothCcTensor g 0 2)
        hδ_lt hδ hδ_lt hδZ hR0 hRphi hTHs hzeroHs hs.1 hs.2
    have hPhi :
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) ≤
          (Cp * R) ^ 2 := by
      simpa only [covariantJetNormSq, Nat.reduceAdd, gm] using hP0.2
    have hRic0 :=
      hricci gm P T hP htie hδ_le hδ0 hδP
        A0 hA0 hP2 hT2
    have hRic :
        covariantJetNormSq (I := I) (M := M) g 2
            ((-2 * s : ℝ) •
              ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T) ≤
          (Br * R) ^ 2 := by
      rw [covariantJetNormSq_smul]
      calc
        (-2 * s) ^ 2 *
            covariantJetNormSq (I := I) (M := M) g 2
              (ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T) ≤
          4 * covariantJetNormSq (I := I) (M := M) g 2
              (ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T) :=
          mul_le_mul_of_nonneg_right
            (by nlinarith only [hs.1, hs.2])
            (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        _ ≤ 4 * (Cr * A0) ^ 2 :=
          mul_le_mul_of_nonneg_left hRic0 (by norm_num)
        _ = (Br * R) ^ 2 := by
          simp only [Br, A0]
          ring
    rw [show Φ s + Ψ s - K =
        lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
          (-2 * s : ℝ) •
            ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T by
      simpa only [Φ, Ψ, K, gm] using
        topKernel_eq (I := I) (M := M) g T hδ hδZ s]
    have hLP :
        covariantJetNormSq (I := I) (M := M) g 2
            (lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
              (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)) ≤
          2 * ((Bl * R) ^ 2 + (Cp * R) ^ 2) := by
      exact (covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add hL hPhi) (by norm_num))
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
            (-2 * s : ℝ) •
              ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2
              (lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)) +
          covariantJetNormSq (I := I) (M := M) g 2
              ((-2 * s : ℝ) •
                ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)) :=
          covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * (2 * ((Bl * R) ^ 2 + (Cp * R) ^ 2) +
          (Br * R) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hLP hRic) (by norm_num)
      _ = Z * R ^ 2 := by
        simp only [Z]
        ring
      _ = (B * R) ^ 2 := by
        rw [mul_pow, show B ^ 2 = Z by
          simpa only [B] using Real.sq_sqrt hZ]
  have hJetRaw :
      covariantJetNormSq (I := I) (M := M) g 2
          (rhsDecompositionTopInt (I := I) (M := M) g T
              hδ_lt hδ hδZ +
            selfTopInt (I := I) (M := M) g T hδ_lt hδ hδZ -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) ≤
        (B * R) ^ 2 := by
    have he := pathIntegralCoeffField_add_sub g (Φ := Φ) (Ψ := Ψ)
      metricPerturbationPathDomain_isOpen hSI
      (rhsDecompositionTop_joint g T hδ_lt hδ hδZ) (selfTop_joint g T hδ hδZ) K
    refine (congrArg (covariantJetNormSq g 2) he).le.trans ?_
    apply pathIntegralCoeffField_jetL2_le g 4 2 (Finset.range (2 + 1))
    exact hkernel
  let A : LowerScaleActionCoefficients g :=
    lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδ hδZ
  have hJetA :
      covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient ≤
        (B * R) ^ 2 := by
    simpa only [A, lowerScaleActionCoefficients] using hJetRaw
  have hBC : B ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hCpt hB]
  have hBCR : B * R ≤ C * R :=
    mul_le_mul_of_nonneg_right hBC hR0
  have hJetC :
      covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient ≤
        (C * R) ^ 2 :=
    hJetA.trans
      (pow_le_pow_left₀ (mul_nonneg hB hR0) hBCR 2)
  change
    (∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (A.secondOrderCoefficient.toSection x) ≤ (C * R) ^ 2) ∧
      covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient ≤ (C * R) ^ 2
  refine ⟨?_, hJetC⟩
  intro x
  have hpt := hpoint A.secondOrderCoefficient x
  have hptfac : Cpt * B ≤ C := by
    dsimp only [C]
    nlinarith only [hB]
  have hptfac0 : 0 ≤ Cpt * B := mul_nonneg hCpt hB
  calc
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (A.secondOrderCoefficient.toSection x) ≤
      Cpt ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient := hpt
    _ ≤ Cpt ^ 2 * (B * R) ^ 2 :=
      mul_le_mul_of_nonneg_left hJetA (sq_nonneg Cpt)
    _ = (Cpt * B * R) ^ 2 := by ring
    _ ≤ (C * R) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hptfac0 hR0)
        (mul_le_mul_of_nonneg_right hptfac hR0) 2

theorem exists_ricciDeTurckRemainder_diagonal_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ κ : ℝ, ∃ D : ℝ → ℝ,
      0 ≤ κ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      let L : LowerScaleActionCoefficients g :=
        lowerScaleActionCoefficients (I := I) (M := M) g g T
          (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ
      deTurckSmoothRemainder (I := I) g g T
            (lt_of_le_of_lt hδ_le (by norm_num)) hδ -
          deTurckSmoothRemainder (I := I) g g
            (0 : SmoothCcTensor g 0 2)
            (lt_of_le_of_lt hδ_le (by norm_num)) hδZ =
        L.secondOrderAction (I := I) (M := M) T + L.firstOrderAction (I := I) (M := M) T ∧
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            (L.secondOrderCoefficient.toSection x) ≤
          (κ * (δ / (1 - δ) ^ 2)) ^ 2) ∧
      covariantJetNormSq (I := I) (M := M) g 2
          (L.firstOrderAction (I := I) (M := M) T) ≤
        (D R * (A + A ^ 2)) ^ 2 := by
  obtain ⟨κ, hκ, hsplit⟩ :=
    lowData_split (I := I) (M := M) g g
  obtain ⟨D, hD, hdiag⟩ :=
    lowA1_act_tame (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨κ, D, hκ, hD, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let L : LowerScaleActionCoefficients g :=
    lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδ hδZ
  have hs := hsplit T hT hδ_le hδ0 hδ hδZ
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [L] using hs.1
  · simpa only [L] using hs.2
  · simpa only [L] using
      hdiag T hT hδ_le hδ0 hδ hδZ R A hR hA hT2 hT3

theorem exists_lowerScaleAction_coefficient_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      let A : LowerScaleActionCoefficients g :=
        lowerScaleActionCoefficients (I := I) (M := M) g g T
          (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ
      covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
          covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 := by
  obtain ⟨K0, hK0, hC0⟩ :=
    lowC0_h2_rf (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨K1, hK1, hC1⟩ :=
    lowC1_h2_rf (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let K : ℝ := K0 + K1
  have hK : 0 ≤ K := add_nonneg hK0 hK1
  refine ⟨K, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  dsimp only
  let A : LowerScaleActionCoefficients g :=
    lowerScaleActionCoefficients (I := I) (M := M) g g T
      (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ
  let X : ℝ := 1 + covariantJetNormSq (I := I) (M := M) g 3 T
  have hX1 : 1 ≤ X := by
    simp only [X]
    linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T]
  have hX36 : X ^ 3 ≤ X ^ 6 :=
    pow_le_pow_right₀ hX1 (by omega)
  have hA0 :
      covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient ≤ K0 * X ^ 6 := by
    simpa only [A, X] using
      hC0 T hT hδ_le hδ0 hδ hδZ
  have hA1 :
      covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ K1 * X ^ 3 := by
    simpa only [A, X] using
      hC1 T hT hδ_le hδ0 hδ hδZ
  change
    covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
        covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ K * X ^ 6
  calc
    covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
        covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤
      K0 * X ^ 6 + K1 * X ^ 3 := add_le_add hA0 hA1
    _ ≤ K0 * X ^ 6 + K1 * X ^ 6 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hX36 hK1) _
    _ = K * X ^ 6 := by simp only [K]; ring

theorem ricciDeTurckRemainder_lowOrder_split
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ κ K : ℝ, 0 ≤ κ ∧ 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      ∃ A : LowerScaleActionCoefficients g,
        deTurckSmoothRemainder (I := I) g g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδ -
            deTurckSmoothRemainder (I := I) g g
              (0 : SmoothCcTensor g 0 2)
              (lt_of_le_of_lt hδ_le (by norm_num)) hδZ =
          A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T ∧
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              (A.secondOrderCoefficient.toSection x) ≤
            (κ * (δ / (1 - δ) ^ 2)) ^ 2) ∧
        (∀ W : SmoothCcTensor g 0 2,
          covariantJetNormSq (I := I) (M := M) g 2
              (A.firstOrderAction (I := I) (M := M) W) ≤
            K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 *
              covariantJetNormSq (I := I) (M := M) g 3 W) ∧
        ∀ W : SmoothCcTensor g 0 2,
          covariantJetNormSq (I := I) (M := M) g 1
              (A.firstOrderAction (I := I) (M := M) W) ≤
            K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 *
              covariantJetNormSq (I := I) (M := M) g 2 W := by
  obtain ⟨κ, hκ, hsplit⟩ :=
    lowData_split (I := I) (M := M) g g
  obtain ⟨K0, hK0, hC0⟩ :=
    lowC0_h2_rf (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨K1, hK1, hC1⟩ :=
    lowC1_h2_rf (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨C3, hC3, hA3⟩ :=
    exists_lowerScaleFirstOrderAction_thirdToSecondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨C2, hC2, hA2⟩ :=
    exists_lowerScaleFirstOrderAction_secondToFirstOrder_bound (I := I) (M := M) hDim g
  let Kc : ℝ := K0 + K1
  let K : ℝ := (C3 ^ 2 + C2 ^ 2) * Kc
  have hKc : 0 ≤ Kc := by
    simpa only [Kc] using add_nonneg hK0 hK1
  have hK : 0 ≤ K := by
    exact mul_nonneg (add_nonneg (sq_nonneg C3) (sq_nonneg C2)) hKc
  refine ⟨κ, K, hκ, hK, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let A : LowerScaleActionCoefficients g :=
    lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδ hδZ
  let X : ℝ := 1 + covariantJetNormSq (I := I) (M := M) g 3 T
  have hX0 : 0 ≤ X := by
    simp only [X]
    linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T]
  have hX1 : 1 ≤ X := by
    simp only [X]
    linarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T]
  have hX36 : X ^ 3 ≤ X ^ 6 :=
    pow_le_pow_right₀ hX1 (by omega)
  have hA0 :
      covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient ≤ K0 * X ^ 6 := by
    simpa only [A, X] using
      hC0 T hT hδ_le hδ0 hδ hδZ
  have hA1 :
      covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ K1 * X ^ 3 := by
    simpa only [A, X] using
      hC1 T hT hδ_le hδ0 hδ hδZ
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
          covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤ Kc * X ^ 6 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A.zeroOrderCoefficient +
          covariantJetNormSq (I := I) (M := M) g 2 A.firstOrderCoefficient ≤
          K0 * X ^ 6 + K1 * X ^ 3 :=
        add_le_add hA0 hA1
      _ ≤ K0 * X ^ 6 + K1 * X ^ 6 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hX36 hK1) _
      _ = Kc * X ^ 6 := by simp only [Kc]; ring
  have hsplitA := hsplit T hT hδ_le hδ0 hδ hδZ
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · simpa only [A] using hsplitA.1
  · simpa only [A] using hsplitA.2
  · intro W
    let JW : ℝ := covariantJetNormSq (I := I) (M := M) g 3 W
    let B : ℝ := Real.sqrt (Kc * X ^ 6)
    let D : ℝ := Real.sqrt JW
    have hQ : 0 ≤ Kc * X ^ 6 :=
      mul_nonneg hKc (pow_nonneg hX0 6)
    have hJW : 0 ≤ JW := by
      simpa only [JW] using
        covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g W
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hBsq : B ^ 2 = Kc * X ^ 6 := by
      simpa only [B] using Real.sq_sqrt hQ
    have hDsq : D ^ 2 = JW := by
      simpa only [D] using Real.sq_sqrt hJW
    have hraw := hA3 A W B D hB hD
      (by simpa only [hBsq] using hcoeff)
      (by rw [hDsq])
    have hC :
        C3 ^ 2 * Kc ≤ (C3 ^ 2 + C2 ^ 2) * Kc :=
      mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (sq_nonneg C2)) hKc
    have htail : 0 ≤ X ^ 6 * JW :=
      mul_nonneg (pow_nonneg hX0 6) hJW
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (A.firstOrderAction (I := I) (M := M) W) ≤ (C3 * B * D) ^ 2 := hraw
      _ = (C3 ^ 2 * Kc) * (X ^ 6 * JW) := by
        rw [show (C3 * B * D) ^ 2 = C3 ^ 2 * B ^ 2 * D ^ 2 by ring,
          hBsq, hDsq]
        ring
      _ ≤ ((C3 ^ 2 + C2 ^ 2) * Kc) * (X ^ 6 * JW) :=
        mul_le_mul_of_nonneg_right hC htail
      _ = K * X ^ 6 * JW := by simp only [K]; ring
      _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 *
          covariantJetNormSq (I := I) (M := M) g 3 W := by
        simp only [X, JW]
  · intro W
    let JW : ℝ := covariantJetNormSq (I := I) (M := M) g 2 W
    let B : ℝ := Real.sqrt (Kc * X ^ 6)
    let D : ℝ := Real.sqrt JW
    have hQ : 0 ≤ Kc * X ^ 6 :=
      mul_nonneg hKc (pow_nonneg hX0 6)
    have hJW : 0 ≤ JW := by
      simpa only [JW] using
        covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hBsq : B ^ 2 = Kc * X ^ 6 := by
      simpa only [B] using Real.sq_sqrt hQ
    have hDsq : D ^ 2 = JW := by
      simpa only [D] using Real.sq_sqrt hJW
    have hraw := hA2 A W B D hB hD
      (by simpa only [hBsq] using hcoeff)
      (by rw [hDsq])
    have hC :
        C2 ^ 2 * Kc ≤ (C3 ^ 2 + C2 ^ 2) * Kc :=
      mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (sq_nonneg C3)) hKc
    have htail : 0 ≤ X ^ 6 * JW :=
      mul_nonneg (pow_nonneg hX0 6) hJW
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (A.firstOrderAction (I := I) (M := M) W) ≤ (C2 * B * D) ^ 2 := hraw
      _ = (C2 ^ 2 * Kc) * (X ^ 6 * JW) := by
        rw [show (C2 * B * D) ^ 2 = C2 ^ 2 * B ^ 2 * D ^ 2 by ring,
          hBsq, hDsq]
        ring
      _ ≤ ((C3 ^ 2 + C2 ^ 2) * Kc) * (X ^ 6 * JW) :=
        mul_le_mul_of_nonneg_right hC htail
      _ = K * X ^ 6 * JW := by simp only [K]; ring
      _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6 *
          covariantJetNormSq (I := I) (M := M) g 2 W := by
        simp only [X, JW]

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry
