/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds

/-!
# Tame bounds for compositions of tensor operators

Apply the two-term Gagliardo–Nirenberg estimate to the covariant Leibniz rule.
The input and output ranks are independent. A covariant tensor is the case
of an operator on rank-zero tensors.
-/

noncomputable section

open MeasureTheory Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- A single sequence controls composition at every differentiation order.
The two energies and pointwise bounds may be chosen independently. -/
def OperatorFieldCompositionJetBound
    (g : SmoothRiemannianMetric I M) (p a b : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (Φ : SmoothCcTensor g a b) (W : SmoothCcTensor g p a) (q : ℕ)
    (ΛΦ ΛW FΦ FW : ℝ), 0 ≤ ΛΦ → 0 ≤ ΛW →
    (∀ x, riemannianFiberNormSq g a b x (Φ.toSection x) ≤ ΛΦ) →
    (∀ x, riemannianFiberNormSq g p a x (W.toSection x) ≤ ΛW) →
    (∑ n ∈ Finset.range (q + 1), ‖iteratedCovGrad g a b n Φ‖ ^ 2) ≤ FΦ →
    (∑ l ∈ Finset.range (q + 1), ‖iteratedCovGrad g p a l W‖ ^ 2) ≤ FW →
    ‖iteratedCovGrad g p b q (ccOperatorFieldComp g p a b Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) q * (C q * (ΛW * FΦ + ΛΦ * FW))

theorem exists_operatorFieldComposition_l2_tame
    (g₀ : SmoothRiemannianMetric I M) (p a b : ℕ) :
    ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧ OperatorFieldCompositionJetBound g₀ p a b C := by
  choose C hC hgrid using
    (fun q => exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le g₀ a p b a q)
  refine ⟨C, hC, ?_⟩
  intro Φ W q ΛΦ ΛW FΦ FW hΛΦ hΛW hΦ0 hW0 hFΦ hFW
  obtain ⟨hgi, hgb⟩ := hgrid q Φ W (Real.sqrt ΛΦ) (Real.sqrt ΛW)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by simpa only [Real.sq_sqrt hΛΦ] using hΦ0)
    (by simpa only [Real.sq_sqrt hΛW] using hW0)
  have hkey := normSq_le_integral_of_pointwise_fiberNormSq_le_rs g₀ p (b + q)
    (iteratedCovGrad g₀ p b q (ccOperatorFieldComp g₀ p a b Φ W))
    (fun x => diagonalGridGrowthFactor (E := E) q *
      ∑ n ∈ Finset.range (q + 1),
        riemannianFiberNormSq g₀ a (b + n) x
            ((iteratedCovGrad g₀ a b n Φ).toSection x)
          * ∑ l ∈ Finset.range (q + 1 - n),
              riemannianFiberNormSq g₀ p (a + l) x
                ((iteratedCovGrad g₀ p a l W).toSection x))
    (hgi.const_mul (diagonalGridGrowthFactor (E := E) q))
    (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
      g₀ q p a b Φ W x)
  refine le_trans hkey ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) q)
  refine le_trans hgb ?_
  refine mul_le_mul_of_nonneg_left ?_ (hC q)
  rw [Real.sq_sqrt hΛΦ, Real.sq_sqrt hΛW]
  exact add_le_add (mul_le_mul_of_nonneg_left hFΦ hΛW) (mul_le_mul_of_nonneg_left hFW hΛΦ)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem OperatorFieldCompositionJetBound.sum_le (g₀ : SmoothRiemannianMetric I M)
    (p a b : ℕ) (amax : ℕ)
    (Φ : SmoothCcTensor g₀ a b) (W : SmoothCcTensor g₀ p a)
    (C2 : ℕ → ℝ) (hC : OperatorFieldCompositionJetBound g₀ p a b C2)
    (ΛΦ ΛW : ℝ) (FΦ FW : ℕ → ℝ) (hΛΦ : 0 ≤ ΛΦ) (hΛW : 0 ≤ ΛW)
    (hΦ0 : ∀ x : M, riemannianFiberNormSq g₀ a b x (Φ.toSection x) ≤ ΛΦ)
    (hW0 : ∀ x : M, riemannianFiberNormSq g₀ p a x (W.toSection x) ≤ ΛW)
    (hFΦ : ∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad g₀ a b q Φ‖ ^ 2 ≤ FΦ i)
    (hFW : ∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad g₀ p a q W‖ ^ 2 ≤ FW i) :
    (∀ x : M, riemannianFiberNormSq g₀ p b x
        ((ccOperatorFieldComp g₀ p a b Φ W).toSection x) ≤ ΛΦ * ΛW) ∧
    (∀ i : ℕ, i ≤ amax →
      ∑ q ∈ Finset.range (i + 1),
        ‖iteratedCovGrad g₀ p b q (ccOperatorFieldComp g₀ p a b Φ W)‖ ^ 2
          ≤
      ∑ q ∈ Finset.range (i + 1),
        diagonalGridGrowthFactor (E := E) q * (C2 q * (ΛW * FΦ q + ΛΦ * FW q))) := by
  constructor
  · intro x
    rw [operatorFieldComposition_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul g₀ p a b x
      (show TensorRSSpace a b I x from Φ.toSection x)
      (show TensorRSSpace p a I x from W.toSection x)) ?_
    exact mul_le_mul (hΦ0 x) (hW0 x)
      (riemannianFiberNormSq_nonneg g₀ p a x _) hΛΦ
  · intro i hi
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ amax := by have := Finset.mem_range.mp hq; omega
    exact hC Φ W q ΛΦ ΛW (FΦ q) (FW q) hΛΦ hΛW hΦ0 hW0
      (hFΦ q hq_le) (hFW q hq_le)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem OperatorFieldCompositionJetBound.sum_mul_le (g₀ : SmoothRiemannianMetric I M)
    (p a b : ℕ) (i : ℕ) (WinVal : ℝ)
    (Φ : SmoothCcTensor g₀ a b) (W : SmoothCcTensor g₀ p a)
    (C2 : ℕ → ℝ) (htwo : OperatorFieldCompositionJetBound g₀ p a b C2)
    (ΛΦ ΛW : ℝ) (KΦ KW : ℕ → ℝ) (hΛΦ : 0 ≤ ΛΦ) (hΛW : 0 ≤ ΛW)
    (hΦ0 : ∀ x : M, riemannianFiberNormSq g₀ a b x (Φ.toSection x) ≤ ΛΦ)
    (hW0 : ∀ x : M, riemannianFiberNormSq g₀ p a x (W.toSection x) ≤ ΛW)
    (hKΦ : ∀ q : ℕ, q ≤ i →
      ∑ q' ∈ Finset.range (q + 1),
        ‖iteratedCovGrad g₀ a b q' Φ‖ ^ 2 ≤ KΦ q * WinVal)
    (hKW : ∀ q : ℕ, q ≤ i →
      ∑ q' ∈ Finset.range (q + 1),
        ‖iteratedCovGrad g₀ p a q' W‖ ^ 2 ≤ KW q * WinVal) :
    ∑ q ∈ Finset.range (i + 1),
      ‖iteratedCovGrad g₀ p b q (ccOperatorFieldComp g₀ p a b Φ W)‖ ^ 2 ≤
    (∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (ΛW * KΦ q + ΛΦ * KW q))) * WinVal := by
  obtain ⟨-, hL2⟩ := OperatorFieldCompositionJetBound.sum_le g₀ p a b i Φ W C2 htwo
    ΛΦ ΛW (fun q => KΦ q * WinVal) (fun q => KW q * WinVal) hΛΦ hΛW hΦ0 hW0 hKΦ hKW
  refine le_trans (hL2 i le_rfl) (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem exists_operatorFieldApply_l2_tame
    (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖iteratedCovGrad g₀ 0 s₀ q
            (operatorFieldApply g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                ‖iteratedCovGrad g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                ‖iteratedCovGrad g₀ 0 b₀ l W‖ ^ 2) := by
  classical
  obtain ⟨C, hC, h⟩ := exists_operatorFieldComposition_l2_tame g₀ 0 b₀ s₀
  refine ⟨diagonalGridGrowthFactor (E := E) q * C q,
    mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) q) (hC q), ?_⟩
  intro Φ W ΛΦ ΛW _ _ hΦ hW
  rw [← operatorFieldComposition_zero_eq_operatorFieldApply, mul_assoc]
  exact h Φ W q (ΛΦ ^ 2) (ΛW ^ 2) _ _ (sq_nonneg _) (sq_nonneg _)
    hΦ hW le_rfl le_rfl

theorem exists_operatorFieldApply_l2_tame_uniform
    (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ), q ≤ a →
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖iteratedCovGrad g₀ 0 s₀ q
            (operatorFieldApply g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                ‖iteratedCovGrad g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                ‖iteratedCovGrad g₀ 0 b₀ l W‖ ^ 2) := by
  choose K hK h using (fun k => exists_operatorFieldApply_l2_tame g₀ b₀ s₀ k)
  refine ⟨(Finset.range (a + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero a)) K,
    (hK 0).trans (Finset.le_sup' K (Finset.mem_range.mpr (Nat.succ_pos a))), ?_⟩
  intro q hq Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  exact (h q Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup).trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' K (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))) (by positivity))

/-- Applying a coefficient to the `m`th derivative costs only the embedding
order `n` in the term containing the differentiated coefficient. The full
`a + m` jet of the input is multiplied by the pointwise coefficient bound. -/
theorem exists_operatorFieldApply_iteratedCovGrad_tame
    (g : SmoothRiemannianMetric I M) (r s a m n : ℕ)
    (hn : 2 * (2 * (Module.finrank ℝ E / 2 + 1) + m) ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g 0 r) (Φ : SmoothCcTensor g (r + m) s)
      {Γ Λ : ℝ}, 0 ≤ Γ → 0 ≤ Λ → covariantJetNormSq g a Φ ≤ Γ ^ 2 →
      (∀ x, riemannianFiberNormSq g (r + m) s x (Φ.toSection x) ≤ Λ ^ 2) →
      ∀ q ≤ a,
        ‖iteratedCovGrad g 0 s q
          (operatorFieldApply g (r + m) s Φ (iteratedCovGrad g 0 r m T))‖ ≤
        C * (Γ * Real.sqrt (covariantJetNormSq g n T) +
          Λ * Real.sqrt (covariantJetNormSq g (a + m) T)) := by
  obtain ⟨K, hK, happ⟩ := exists_operatorFieldApply_l2_tame_uniform g (r + m) s a
  obtain ⟨D, hD, hemb⟩ := exists_sum_fiberNormSq_iteratedCovGrad_le_l2Jet_sq g 0 r m n hn
  refine ⟨Real.sqrt K * (D + 1), by positivity, ?_⟩
  intro T Φ Γ Λ hΓ hΛ hΦ hs q hq
  let L := Real.sqrt (covariantJetNormSq g n T)
  let H := Real.sqrt (covariantJetNormSq g (a + m) T)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = covariantJetNormSq g n T :=
    Real.sq_sqrt (covariantJetNormSq_nonneg g T)
  have hH2 : H ^ 2 = covariantJetNormSq g (a + m) T :=
    Real.sq_sqrt (covariantJetNormSq_nonneg g T)
  have hW : ∀ x, riemannianFiberNormSq g 0 (r + m) x
      ((iteratedCovGrad g 0 r m T).toSection x) ≤ (D * L) ^ 2 := by
    intro x
    rw [mul_pow, hL2]
    refine le_trans ?_ (hemb T x)
    exact Finset.single_le_sum
      (f := fun i => riemannianFiberNormSq g 0 (r + i) x ((iteratedCovGrad g 0 r i T).toSection x))
      (fun i _ => riemannianFiberNormSq_nonneg g 0 (r + i) x _)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hhigh : covariantJetNormSq g q (iteratedCovGrad g 0 r m T) ≤ H ^ 2 := by
    rw [hH2]
    exact (covariantJetNormSq_iteratedCovGrad_le g q m T).trans
      (covariantJetNormSq_mono g (Nat.add_le_add_right hq m) T)
  have hb := (happ q hq Φ _ Λ (D * L) hΛ (mul_nonneg hD hL) hs hW).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ((covariantJetNormSq_mono g hq Φ).trans hΦ) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hhigh (sq_nonneg _))) hK)
  refine le_trans (b := Real.sqrt K * (D * L * Γ + Λ * H)) ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK, add_sq, mul_pow (D * L), mul_pow Λ]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (by linarith only [show 0 ≤ 2 * (D * L * Γ) * (Λ * H) by positivity]) hK)
  · rw [mul_assoc (Real.sqrt K)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    linarith only [show 0 ≤ Γ * L by positivity, show 0 ≤ D * (Λ * H) by positivity]

/-- A second-order operator loses just one derivative apart from the term
weighted by the principal coefficient. The ranks of the input and output
are independent, and the weight may vanish. -/
theorem exists_secondOrder_operatorFieldApply_tame
    (g : SmoothRiemannianMetric I M) (r s a : ℕ)
    (ha : 2 * (2 * (Module.finrank ℝ E / 2 + 1) + 2) ≤ a + 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : SmoothCcTensor g 0 r)
      (A : SmoothCcTensor g r s) (B : SmoothCcTensor g (r + 1) s)
      (C : SmoothCcTensor g (r + 2) s) {Γ Λ w : ℝ},
      0 ≤ Γ → 0 ≤ Λ → 0 ≤ w →
      (∀ x, riemannianFiberNormSq g r s x (A.toSection x) ≤ Λ ^ 2) →
      (∀ x, riemannianFiberNormSq g (r + 1) s x (B.toSection x) ≤ Λ ^ 2) →
      (∀ x, riemannianFiberNormSq g (r + 2) s x (C.toSection x) ≤ (Λ * w) ^ 2) →
      covariantJetNormSq g a A ≤ Γ ^ 2 → covariantJetNormSq g a B ≤ Γ ^ 2 →
      covariantJetNormSq g a C ≤ Γ ^ 2 → ∀ q ≤ a,
      ‖iteratedCovGrad g 0 s q
        (operatorFieldApply g r s A (iteratedCovGrad g 0 r 0 T) +
         operatorFieldApply g (r + 1) s B (iteratedCovGrad g 0 r 1 T) +
         operatorFieldApply g (r + 2) s C (iteratedCovGrad g 0 r 2 T))‖ ≤
      K * (Γ + Λ) * (w * Real.sqrt (covariantJetNormSq g (a + 2) T) +
        Real.sqrt (covariantJetNormSq g (a + 1) T)) := by
  obtain ⟨K₀, hK₀, h₀⟩ := exists_operatorFieldApply_iteratedCovGrad_tame g r s a 0 (a + 1) (by omega)
  obtain ⟨K₁, hK₁, h₁⟩ := exists_operatorFieldApply_iteratedCovGrad_tame g r s a 1 (a + 1) (by omega)
  obtain ⟨K₂, hK₂, h₂⟩ := exists_operatorFieldApply_iteratedCovGrad_tame g r s a 2 (a + 1) ha
  refine ⟨K₀ + K₁ + K₂, by positivity, ?_⟩
  intro T A B C Γ Λ w hΓ hΛ hw hA hB hC hAj hBj hCj q hq
  let L := Real.sqrt (covariantJetNormSq g (a + 1) T)
  let H := Real.sqrt (covariantJetNormSq g (a + 2) T)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hlow : Γ * L + Λ * L ≤ (Γ + Λ) * (w * H + L) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hw hH)) (add_nonneg hΓ hΛ)
  have htop : Γ * L + Λ * w * H ≤ (Γ + Λ) * (w * H + L) := by
    linarith only [show 0 ≤ Γ * (w * H) by positivity, show 0 ≤ Λ * L by positivity]
  have hlow₀ : Γ * L + Λ * Real.sqrt (covariantJetNormSq g (a + 0) T) ≤
      (Γ + Λ) * (w * H + L) :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (covariantJetNormSq_mono g (Nat.le_succ a) T)) hΛ)).trans hlow
  rw [iteratedCovGrad_add, iteratedCovGrad_add, mul_assoc (K₀ + K₁ + K₂),
    add_mul (K₀ + K₁), add_mul K₀]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (h₀ T A hΓ hΛ hAj hA q hq).trans (mul_le_mul_of_nonneg_left hlow₀ hK₀)
  · exact (h₁ T B hΓ hΛ hBj hB q hq).trans (mul_le_mul_of_nonneg_left hlow hK₁)
  · exact (h₂ T C hΓ (mul_nonneg hΛ hw) hCj hC q hq).trans (mul_le_mul_of_nonneg_left htop hK₂)

end DifferentialGeometry.Analysis.Sobolev

end
