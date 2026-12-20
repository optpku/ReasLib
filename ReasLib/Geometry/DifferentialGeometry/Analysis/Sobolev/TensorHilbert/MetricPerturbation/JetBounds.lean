/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCore

/-! # Jet estimates for coefficients depending on a metric

On a fixed Sobolev ball of perturbations, control both a coefficient and
its increment. The same radius works under composition, including when
the two factors require different numbers of covariant derivatives.
-/

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc slotInsertEndoCc_sub)

omit [NeZero (Module.finrank ℝ E)] in
/-- Pass an inverse metric increment through any number of passive slots.
This costs a square root of the dimension for each extra slot. -/
theorem covariantJetNormSq_slotInsertEndoCc_metricComparison_sub_le
    (g a b : SmoothRiemannianMetric I M) (p m : ℕ) {X : ℝ}
    (h : covariantJetNormSq g m
      (inverseMetricDifferenceSlotCoefficient g a - inverseMetricDifferenceSlotCoefficient g b) ≤
      X ^ 2) :
    covariantJetNormSq g m
      (slotInsertEndoCc g (p + 1) (metricComparisonEndomorphismField g a) -
        slotInsertEndoCc g (p + 1) (metricComparisonEndomorphismField g b)) ≤
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ p) * X) ^ 2 := by
  rw [← slotInsertEndoCc_sub, mul_pow, Real.sq_sqrt (by positivity)]
  have hs := covariantJetNormSq_slotInsertEndoCc_add_le g 1 p m
    (metricComparisonEndomorphismField g a - metricComparisonEndomorphismField g b)
  rw [Nat.add_comm 1 p, slotInsertEndoCc_sub g 1,
    slotInsertEndoCc_sub_eq_inverseMetricDifferenceSlotCoefficient_sub] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- Lipschitz and size bounds for the covariant jets of a metric coefficient
on the closed H^σ ball of radius ρ about the reference metric. -/
structure MetricCoefficientJetBounds (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (m : ℕ) {r s : ℕ} (F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g r s)
    (ρ C B : ℝ) : Prop where
  sub_le : ∀ (T U : SmoothCcTensor g 0 2) (gT gU : SmoothRiemannianMetric I M),
    (∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w = g.inner y v w + ccTensorBilinSymm g T y v w) →
    (∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w = g.inner y v w + ccTensorBilinSymm g U y v w) →
    ‖ccTensorToHs g 2 σ T‖ ≤ ρ → ‖ccTensorToHs g 2 σ U‖ ≤ ρ →
    covariantJetNormSq g m (F gT T - F gU U) ≤ (C * ‖ccTensorToHs g 2 σ (T - U)‖) ^ 2
  le : ∀ (T : SmoothCcTensor g 0 2) (gT : SmoothRiemannianMetric I M),
    (∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w = g.inner y v w + ccTensorBilinSymm g T y v w) →
    ‖ccTensorToHs g 2 σ T‖ ≤ ρ → covariantJetNormSq g m (F gT T) ≤ B ^ 2

namespace MetricCoefficientJetBounds

variable {g : SmoothRiemannianMetric I M} {σ ρ C B D R : ℝ} {a b c m n k : ℕ}

/-- A bound at the reference metric and a Lipschitz bound give a size
bound throughout the same ball. -/
theorem of_sub_le {F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g b c}
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbase : covariantJetNormSq g m (F g 0) ≤ B ^ 2)
    (hsub : ∀ (T U : SmoothCcTensor g 0 2) (gT gU : SmoothRiemannianMetric I M),
      (∀ (y : M) (v w : TangentSpace I y),
        gT.inner y v w = g.inner y v w + ccTensorBilinSymm g T y v w) →
      (∀ (y : M) (v w : TangentSpace I y),
        gU.inner y v w = g.inner y v w + ccTensorBilinSymm g U y v w) →
      ‖ccTensorToHs g 2 σ T‖ ≤ ρ → ‖ccTensorToHs g 2 σ U‖ ≤ ρ →
      covariantJetNormSq g m (F gT T - F gU U) ≤ (C * ‖ccTensorToHs g 2 σ (T - U)‖) ^ 2) :
    MetricCoefficientJetBounds g σ m F ρ C (C * ρ + B) := by
  refine ⟨hsub, ?_⟩
  intro T gT ht hT
  have hd := hsub T 0 gT g ht
    (by intro y v w; rw [ccTensorBilinSymm_zero_apply, add_zero]) hT
    (by rwa [ccTensorToHs_zero, norm_zero])
  rw [sub_zero] at hd
  have hd' := hd.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT hC) 2)
  simpa only [sub_add_cancel] using covariantJetNormSq_add_le_sq g (mul_nonneg hC hρ) hB hd' hbase

/-- A squared bound for the increment in the source controls the target
increment. Keep both endpoint estimates on the same ball. -/
theorem pair_le
    {F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g b c}
    (hF : MetricCoefficientJetBounds g σ m F ρ C B)
    (T U : SmoothCcTensor g 0 2) (gT gU : SmoothRiemannianMetric I M)
    (ht : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w = g.inner y v w + ccTensorBilinSymm g T y v w)
    (hu : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w = g.inner y v w + ccTensorBilinSymm g U y v w)
    (hT : ‖ccTensorToHs g 2 σ T‖ ≤ ρ) (hU : ‖ccTensorToHs g 2 σ U‖ ≤ ρ)
    {X : ℝ} (hX : ‖ccTensorToHs g 2 σ (T - U)‖ ^ 2 ≤ X) :
    covariantJetNormSq g m (F gT T - F gU U) ≤ C ^ 2 * X ∧
    covariantJetNormSq g m (F gT T) ≤ B ^ 2 ∧ covariantJetNormSq g m (F gU U) ≤ B ^ 2 := by
  refine ⟨(hF.sub_le T U gT gU ht hu hT hU).trans ?_, hF.le T gT ht hT, hF.le U gU hu hU⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hX (sq_nonneg _)

/-- Restriction to a smaller closed ball. -/
theorem mono {F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g b c}
    (hF : MetricCoefficientJetBounds g σ m F ρ C B) {ε : ℝ} (h : ε ≤ ρ) :
    MetricCoefficientJetBounds g σ m F ε C B :=
  ⟨fun T U gT gU ht hu hT hU => hF.sub_le T U gT gU ht hu (hT.trans h) (hU.trans h),
    fun T gT ht hT => hF.le T gT ht (hT.trans h)⟩

/-- Push both estimates through a fixed linear operation. -/
theorem map {r s : ℕ}
    {F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g b c}
    (hF : MetricCoefficientJetBounds g σ m F ρ C B)
    (L : SmoothCcTensor g b c → SmoothCcTensor g r s)
    (hsub : ∀ X Y, L (X - Y) = L X - L Y)
    {K : ℝ}
    (hL : ∀ X, covariantJetNormSq g k (L X) ≤ K ^ 2 * covariantJetNormSq g m X) :
    MetricCoefficientJetBounds g σ k (fun t T => L (F t T)) ρ (K * C) (K * B) := by
  constructor
  · intro T U gT gU ht hu hT hU
    rw [← hsub, mul_assoc, mul_pow]
    exact (hL _).trans (mul_le_mul_of_nonneg_left
      (hF.sub_le T U gT gU ht hu hT hU) (sq_nonneg _))
  · intro T gT ht hT
    rw [mul_pow]
    exact (hL _).trans (mul_le_mul_of_nonneg_left (hF.le T gT ht hT) (sq_nonneg _))

/-- Composition costs one product estimate for both bounds. -/
theorem comp
    {F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g b c}
    {W : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g a b}
    (hF : MetricCoefficientJetBounds g σ m F ρ C B)
    (hW : MetricCoefficientJetBounds g σ n W ρ D R)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R)
    {K : ℝ} (hK : 0 ≤ K)
    (hcomp : ∀ (Φ : SmoothCcTensor g b c) (V : SmoothCcTensor g a b) (X Y : ℝ),
      0 ≤ X → 0 ≤ Y → covariantJetNormSq g m Φ ≤ X ^ 2 → covariantJetNormSq g n V ≤ Y ^ 2 →
      covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ V) ≤ (K * X * Y) ^ 2) :
    MetricCoefficientJetBounds g σ k (fun t T => ccOperatorFieldComp g a b c (F t T) (W t T))
      ρ (K * (C * R + B * D)) (K * B * R) := by
  constructor
  · intro T U gT gU ht hu hT hU
    have hd := covariantJetNormSq_operatorFieldComposition_sub_le_sq hK hcomp
      (F gT T) (F gU U) (W gT T) (W gU U)
      (C * ‖ccTensorToHs g 2 σ (T - U)‖) B R (D * ‖ccTensorToHs g 2 σ (T - U)‖)
      (by positivity) hB hR (by positivity)
      (hF.sub_le T U gT gU ht hu hT hU) (hF.le U gU hu hU)
      (hW.le T gT ht hT) (hW.sub_le T U gT gU ht hu hT hU)
    exact hd.trans_eq (by ring)
  · intro T gT ht hT
    exact hcomp _ _ B R hB hR (hF.le T gT ht hT) (hW.le T gT ht hT)

end MetricCoefficientJetBounds

end DifferentialGeometry.Analysis.Sobolev
