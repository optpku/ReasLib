/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Deviation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.MetricPath
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CurvatureMonomialJetBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.CompositionJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_add_le riemannianFiberNormSq_sub_le)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open RicciDeTurckLowOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section Window

def HasMoserTameBounds (g : SmoothRiemannianMetric I M) {r c : ℕ}
    (T : SmoothCcTensor g 0 2) (A : ℕ → ℝ) (S : ℝ)
    (X : SmoothCcTensor g r c) : Prop :=
  0 ≤ S ∧
  (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r c x
    (X.toSection x) ≤ S ^ 2) ∧
  (∀ n : ℕ, covariantJetNormSq (I := I) (M := M) g n X ≤
    A n * (1 + covariantJetNormSq (I := I) (M := M) g n T))

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.coefficient_nonneg {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S : ℝ}
    {X : SmoothCcTensor g r c} (h : HasMoserTameBounds (I := I) (M := M) g T A S X)
    (n : ℕ) : 0 ≤ A n := by
  have hpos : (0 : ℝ) < 1 + covariantJetNormSq (I := I) (M := M) g n T := by
    have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
    linarith
  have hle := h.2.2 n
  have hX := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g X
  nlinarith [hle, hX, hpos]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.mono {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A A' : ℕ → ℝ} {S S' : ℝ}
    {X : SmoothCcTensor g r c} (h : HasMoserTameBounds (I := I) (M := M) g T A S X)
    (hA : ∀ n, A n ≤ A' n) (hS : S ≤ S') :
    HasMoserTameBounds (I := I) (M := M) g T A' S' X := by
  refine ⟨le_trans h.1 hS, fun x => ?_, fun n => ?_⟩
  · exact (h.2.1 x).trans (by nlinarith [h.1, hS])
  · refine (h.2.2 n).trans (mul_le_mul_of_nonneg_right (hA n) ?_)
    have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
    linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.const (g : SmoothRiemannianMetric I M) {r c : ℕ}
    (X : SmoothCcTensor g r c) :
    ∃ (A : ℕ → ℝ) (S : ℝ), ∀ T : SmoothCcTensor g 0 2,
      HasMoserTameBounds (I := I) (M := M) g T A S X := by
  classical
  obtain ⟨K, hK0, hK⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g r c X
  refine ⟨fun n => covariantJetNormSq (I := I) (M := M) g n X, Real.sqrt K, fun T => ?_⟩
  refine ⟨Real.sqrt_nonneg _, fun x => ?_, fun n => ?_⟩
  · rw [Real.sq_sqrt hK0]
    exact hK x
  · have hT := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
    nlinarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g X]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.add {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A B : ℕ → ℝ} {S U : ℝ}
    {X Y : SmoothCcTensor g r c}
    (hX : HasMoserTameBounds (I := I) (M := M) g T A S X)
    (hY : HasMoserTameBounds (I := I) (M := M) g T B U Y) :
    HasMoserTameBounds (I := I) (M := M) g T (fun n => 2 * (A n + B n))
      (Real.sqrt (2 * S ^ 2 + 2 * U ^ 2)) (X + Y) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_, fun n => ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    rw [SmoothCcTensor.toSection_add]
    exact le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g r c x
      (X.toSection x) (Y.toSection x))
      (by nlinarith [hX.2.1 x, hY.2.1 x])
  · have hT : (0 : ℝ) ≤ 1 + covariantJetNormSq (I := I) (M := M) g n T := by
      have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
      linarith
    exact le_trans (covariantJetNormSq_add_le (I := I) (M := M) g n X Y)
      (by nlinarith [hX.2.2 n, hY.2.2 n])

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.sub {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A B : ℕ → ℝ} {S U : ℝ}
    {X Y : SmoothCcTensor g r c}
    (hX : HasMoserTameBounds (I := I) (M := M) g T A S X)
    (hY : HasMoserTameBounds (I := I) (M := M) g T B U Y) :
    HasMoserTameBounds (I := I) (M := M) g T (fun n => 2 * (A n + B n))
      (Real.sqrt (2 * S ^ 2 + 2 * U ^ 2)) (X - Y) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_, fun n => ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    rw [SmoothCcTensor.toSection_sub]
    exact le_trans (riemannianFiberNormSq_sub_le (I := I) (M := M) g r c x
      (X.toSection x) (Y.toSection x))
      (by nlinarith [hX.2.1 x, hY.2.1 x])
  · have hT : (0 : ℝ) ≤ 1 + covariantJetNormSq (I := I) (M := M) g n T := by
      have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
      linarith
    exact le_trans (covariantJetNormSq_sub_le (I := I) (M := M) g n X Y)
      (by nlinarith [hX.2.2 n, hY.2.2 n])

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.smul {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S : ℝ} {X : SmoothCcTensor g r c}
    (a : ℝ) (h : HasMoserTameBounds (I := I) (M := M) g T A S X) :
    HasMoserTameBounds (I := I) (M := M) g T (fun n => a ^ 2 * A n) (|a| * S) (a • X) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1, fun x => ?_, fun n => ?_⟩
  · rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (h.2.1 x) (sq_nonneg a)
  · rw [covariantJetNormSq_smul]
    have hT : (0 : ℝ) ≤ 1 + covariantJetNormSq (I := I) (M := M) g n T := by
      have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
      linarith
    calc
      a ^ 2 * covariantJetNormSq (I := I) (M := M) g n X ≤
          a ^ 2 * (A n * (1 + covariantJetNormSq (I := I) (M := M) g n T)) :=
        mul_le_mul_of_nonneg_left (h.2.2 n) (sq_nonneg a)
      _ = a ^ 2 * A n * (1 + covariantJetNormSq (I := I) (M := M) g n T) := by ring

end Window

section Transfer

omit [BoundarylessManifold I M] in
theorem HasMoserTameBounds.operatorFieldComposition
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (T : SmoothCcTensor g 0 2) (A B : ℕ → ℝ) (S U : ℝ)
        (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        HasMoserTameBounds (I := I) (M := M) g T A S Φ →
        HasMoserTameBounds (I := I) (M := M) g T B U W →
        HasMoserTameBounds (I := I) (M := M) g T
          (fun n => C n * (U ^ 2 * A n + S ^ 2 * B n)) (S * U)
          (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) := by
  obtain ⟨C, hC0, hC⟩ := operatorFieldComposition_hn_sup_bound (I := I) (M := M) g p r c
  refine ⟨C, hC0, ?_⟩
  intro T A B S U Φ W hΦ hW
  refine ⟨mul_nonneg hΦ.1 hW.1, fun x => ?_, fun n => ?_⟩
  · rw [operatorFieldComposition_toSection (I := I) (M := M) g p r c Φ W x]
    have h := riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g p r c x
      (show TensorRSSpace r c I x from Φ.toSection x)
      (show TensorRSSpace p r I x from W.toSection x)
    have hΦx := hΦ.2.1 x
    have hWx := hW.2.1 x
    have hΦ0 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r c x
      (Φ.toSection x)
    have hW0 := riemannianFiberNormSq_nonneg (I := I) (M := M) g p r x
      (W.toSection x)
    have hmul : riemannianFiberNormSq (I := I) (M := M) g r c x (Φ.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g p r x (W.toSection x) ≤
        (S * U) ^ 2 := by nlinarith [sq_nonneg S, sq_nonneg U]
    simpa using h.trans hmul
  · have hjet := hC n Φ W S U hΦ.1 hW.1 hΦ.2.1 hW.2.1
    have hjet' : covariantJetNormSq (I := I) (M := M) g n
        (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
        C n * (U ^ 2 * covariantJetNormSq (I := I) (M := M) g n Φ +
          S ^ 2 * covariantJetNormSq (I := I) (M := M) g n W) := by
      simpa only [covariantJetNormSq] using hjet
    have hT : (0 : ℝ) ≤ 1 + covariantJetNormSq (I := I) (M := M) g n T := by
      have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
      linarith
    refine hjet'.trans ?_
    have h1 := hΦ.2.2 n
    have h2 := hW.2.2 n
    have hstep : U ^ 2 * covariantJetNormSq (I := I) (M := M) g n Φ +
        S ^ 2 * covariantJetNormSq (I := I) (M := M) g n W ≤
        (U ^ 2 * A n + S ^ 2 * B n) *
          (1 + covariantJetNormSq (I := I) (M := M) g n T) := by
      calc
        U ^ 2 * covariantJetNormSq (I := I) (M := M) g n Φ +
            S ^ 2 * covariantJetNormSq (I := I) (M := M) g n W ≤
            U ^ 2 * (A n * (1 + covariantJetNormSq (I := I) (M := M) g n T)) +
              S ^ 2 * (B n * (1 + covariantJetNormSq (I := I) (M := M) g n T)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg U))
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg S))
        _ = (U ^ 2 * A n + S ^ 2 * B n) *
            (1 + covariantJetNormSq (I := I) (M := M) g n T) := by ring
    calc
      C n * (U ^ 2 * covariantJetNormSq (I := I) (M := M) g n Φ +
          S ^ 2 * covariantJetNormSq (I := I) (M := M) g n W) ≤
          C n * ((U ^ 2 * A n + S ^ 2 * B n) *
            (1 + covariantJetNormSq (I := I) (M := M) g n T)) :=
        mul_le_mul_of_nonneg_left hstep (hC0 n)
      _ = C n * (U ^ 2 * A n + S ^ 2 * B n) *
          (1 + covariantJetNormSq (I := I) (M := M) g n T) := by ring

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
/-- Pointwise bounds on every derivative transport both parts of a
Moser estimate with the same constant and no sum over lower orders. -/
theorem HasMoserTameBounds.of_pointwise_iteratedCovGrad_le
    {g : SmoothRiemannianMetric I M} {a b a' b' : ℕ}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S K : ℝ}
    {X : SmoothCcTensor g a b} {Y : SmoothCcTensor g a' b'}
    (hK : 0 ≤ K)
    (hxy : ∀ i x,
      riemannianFiberNormSq g a (b + i) x ((iteratedCovGrad g a b i X).toSection x) ≤
        K * riemannianFiberNormSq g a' (b' + i) x ((iteratedCovGrad g a' b' i Y).toSection x))
    (h : HasMoserTameBounds g T A S Y) :
    HasMoserTameBounds g T (fun n => K * A n) (Real.sqrt K * S) X := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h.1, fun x => ?_, fun n => ?_⟩
  · rw [mul_pow, Real.sq_sqrt hK]
    exact (hxy 0 x).trans (mul_le_mul_of_nonneg_left (h.2.1 x) hK)
  · rw [mul_assoc]
    exact (covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g X Y hxy n).trans
      (mul_le_mul_of_nonneg_left (h.2.2 n) hK)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.slotExtend {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S : ℝ} {Φ : SmoothCcTensor g r c}
    (h : HasMoserTameBounds (I := I) (M := M) g T A S Φ) :
    HasMoserTameBounds (I := I) (M := M) g T
      (fun n => (Module.finrank ℝ E : ℝ) * A n)
      (Real.sqrt (Module.finrank ℝ E : ℝ) * S)
      (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g r c Φ) := by
  exact HasMoserTameBounds.of_pointwise_iteratedCovGrad_le (Nat.cast_nonneg _)
    (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le g r c Φ) h

omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.reindexContravariantSlots
    {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S : ℝ} {R : SmoothCcTensor g r c}
    (ρ : Equiv.Perm (Fin r)) (h : HasMoserTameBounds (I := I) (M := M) g T A S R) :
    HasMoserTameBounds (I := I) (M := M) g T A S
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.reindexCoefficientInputSlots
        (I := I) (M := M) g r c R ρ) := by
  have heq := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g r c R ρ
  refine ⟨h.1, fun x => ?_, fun n => ?_⟩
  · have hx := heq 0 x
    simp only [iteratedCovGrad_zero, Nat.add_zero] at hx
    rw [hx]
    exact h.2.1 x
  · have hstep := covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le (I := I) (M := M) g
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.reindexCoefficientInputSlots
        (I := I) (M := M) g r c R ρ) R
      (fun i x => le_of_eq (by rw [heq i x, one_mul])) n
    rw [one_mul] at hstep
    exact hstep.trans (h.2.2 n)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.permuteCovariantSlots
    {g : SmoothRiemannianMetric I M} {r c : ℕ}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S : ℝ} {Φ : SmoothCcTensor g r c}
    (σ : Equiv.Perm (Fin c)) (h : HasMoserTameBounds (I := I) (M := M) g T A S Φ) :
    HasMoserTameBounds (I := I) (M := M) g T A S
      (rsDomDomCongrSection (I := I) (M := M) g r c σ Φ) := by
  have heq : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g r (c + i) x
        ((iteratedCovGrad (I := I) g r c i
          (rsDomDomCongrSection (I := I) (M := M) g r c σ Φ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (c + i) x
        ((iteratedCovGrad (I := I) g r c i Φ).toSection x) := by
    intro i x
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
      (I := I) (M := M) g r c σ Φ
      (rsDomDomCongrSection (I := I) (M := M) g r c σ Φ)
      (fun y d => by
        rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  refine ⟨h.1, fun x => ?_, fun n => ?_⟩
  · have := heq 0 x
    simp only [iteratedCovGrad_zero, Nat.add_zero] at this
    rw [this]
    exact h.2.1 x
  · have hstep := covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le (I := I) (M := M) g
      (rsDomDomCongrSection (I := I) (M := M) g r c σ Φ) Φ
      (fun i x => le_of_eq (by rw [heq i x, one_mul])) n
    rw [one_mul] at hstep
    exact hstep.trans (h.2.2 n)

end Transfer

section Core

def IsControlledMetricPerturbation (g g₁ : SmoothRiemannianMetric I M)
    (P T : SmoothCcTensor g 0 2) (δ₀ : ℝ) : Prop :=
  (∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    gFibreOpBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g P) δ) ∧
  (∀ (x : M) (u v : TangentSpace I x),
    g₁.inner x u v = g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) ∧
  (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x (P.toSection x) ≤
    ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) ∧
  (∀ n : ℕ, covariantJetNormSq (I := I) (M := M) g n P ≤
    covariantJetNormSq (I := I) (M := M) g n T)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.reference {g : SmoothRiemannianMetric I M}
    {T : SmoothCcTensor g 0 2} {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀)
    (hTsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) :
    HasMoserTameBounds (I := I) (M := M) g T (fun _ => 1)
      ((Module.finrank ℝ E : ℝ) * δ₀) T := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ₀0, hTsup, fun n => ?_⟩
  rw [one_mul]
  have := covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.symmetrization
    (g : SmoothRiemannianMetric I M) {δ₀ : ℝ}
    (hδ₀0 : 0 ≤ δ₀) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ T : SmoothCcTensor g 0 2,
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (ccTensor02Symm (I := I) (M := M) g T) := by
  refine ⟨fun _ => 1, (Module.finrank ℝ E : ℝ) * δ₀, ?_⟩
  intro T hTsup
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ₀0, fun x => ?_, fun n => ?_⟩
  · refine le_trans ?_ (hTsup x)
    simpa only [iteratedCovGrad_zero, Nat.add_zero] using
      DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le g T 0 x
  · rw [one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _)
        (DifferentialGeometry.Analysis.Spectral.norm_iteratedCovGrad_tensorSymmetrization_le g T i) 2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem sharpFlatEndomorphism_slot_zero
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

theorem HasMoserTameBounds.sharpFlatEndomorphism (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (sharpFlatEndoCc (I := I) g g₁) := by
  classical
  have hkey : ∀ n : ℕ, ∃ Λ K : ℝ, 0 ≤ Λ ∧ 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 1 1 x
            ((sharpFlatEndoCc (I := I) g g₁).toSection x) ≤ Λ ^ 2) ∧
          covariantJetNormSq (I := I) (M := M) g n (sharpFlatEndoCc (I := I) g g₁) ≤
            K * (1 + covariantJetNormSq (I := I) (M := M) g n P) := by
    intro n
    obtain ⟨Λ, Flow, hΛ, hFlow0, hFlow⟩ :=
      sharpFlatEndoCc_lowOrder_jetL2_radiusFree (I := I) (M := M) g
        (2 * Module.finrank ℝ E + 10 + n) hδ₀
        (Λ₀ := (Module.finrank ℝ E : ℝ) * δ₀)
        (mul_nonneg (Nat.cast_nonneg _) hδ₀0)
    refine ⟨Λ, Flow n, hΛ, hFlow0 n, ?_⟩
    rintro T g₁ P ⟨⟨δ, hδ0, hδ_le, hδ⟩, htie, hPsup, hPT⟩
    obtain ⟨h1, h2⟩ := hFlow g₁ P htie hδ_le hδ0 hδ hPsup
    exact ⟨h1, by simpa only [covariantJetNormSq] using h2 n (by omega)⟩
  choose Λf Kf hΛf hKf hmain using hkey
  refine ⟨Kf, Λf 0, ?_⟩
  intro T g₁ P hpert
  refine ⟨hΛf 0, fun x => (hmain 0 T g₁ P hpert).1 x, fun n => ?_⟩
  refine (hmain n T g₁ P hpert).2.trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [hpert.2.2.2 n]) (hKf n)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasMoserTameBounds.slotInsertEndomorphism {g : SmoothRiemannianMetric I M}
    {T : SmoothCcTensor g 0 2} {A : ℕ → ℝ} {S : ℝ} (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (h : HasMoserTameBounds (I := I) (M := M) g T A S
      (slotInsertEndoCc (I := I) (M := M) g 0 Λ)) :
    HasMoserTameBounds (I := I) (M := M) g T
      (fun n => (Module.finrank ℝ E : ℝ) ^ s * A n)
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ s) * S)
      (slotInsertEndoCc (I := I) (M := M) g s Λ) := by
  exact HasMoserTameBounds.of_pointwise_iteratedCovGrad_le (by positivity)
    (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo g s Λ) h

theorem HasMoserTameBounds.metricComparisonEndomorphismSlot
    (g : SmoothRiemannianMetric I M)
    (s : ℕ) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (slotInsertEndoCc (I := I) (M := M) g s
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) := by
  obtain ⟨A, S, hwin⟩ :=
    HasMoserTameBounds.sharpFlatEndomorphism (I := I) (M := M) g hδ₀0 hδ₀
  refine ⟨fun n => (Module.finrank ℝ E : ℝ) ^ s * A n,
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ s) * S, ?_⟩
  intro T g₁ P hpert
  refine HasMoserTameBounds.slotInsertEndomorphism (I := I) (M := M) s _ ?_
  rw [← sharpFlatEndomorphism_slot_zero (I := I) (M := M) g g₁]
  exact hwin T g₁ P hpert

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [CompactSpace M] [T2Space M] in
private lemma metricComparisonEndomorphism_unitModel
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricComparisonEndomorphism (I := I) g g x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM,
    ContinuousLinearMap.id_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [CompactSpace M] in
private lemma metricComparisonEndomorphism_sub_decomposition
    (g g₁ : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField (I := I) (M := M) g g₁ =
      metricComparisonDifferenceEndomorphismField (I := I) g g₁ +
        metricComparisonEndomorphismField (I := I) (M := M) g g := by
  apply ContMDiffSection.ext
  intro x
  rw [show ((metricComparisonDifferenceEndomorphismField (I := I) g g₁ +
        metricComparisonEndomorphismField (I := I) (M := M) g g) x) =
      metricComparisonDifferenceEndomorphismField (I := I) g g₁ x +
        metricComparisonEndomorphismField (I := I) (M := M) g g x from by
    rw [ContMDiffSection.coe_add]; rfl]
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphismField_apply, add_apply]
  rw [show (metricComparisonDifferenceEndomorphismField (I := I) g g₁ x) =
      metricComparisonDifferenceEndomorphism (I := I) g g₁ x from rfl]
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_unitModel, ContinuousLinearMap.id_apply]
  rw [metricComparisonEndomorphism_eq_diff_add_id]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotInsertEndomorphism_add (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    slotInsertEndoCc (I := I) (M := M) g s (A + B) =
      slotInsertEndoCc (I := I) (M := M) g s A +
        slotInsertEndoCc (I := I) (M := M) g s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((slotInsertEndoCc (I := I) (M := M) g s A +
        slotInsertEndoCc (I := I) (M := M) g s B).toSection x) =
      (slotInsertEndoCc (I := I) (M := M) g s A).toSection x +
        (slotInsertEndoCc (I := I) (M := M) g s B).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [add_apply]
  simp only [slotInsertEndoCc_toSection]
  rw [show ((A + B) x) = A x + B x from by rw [ContMDiffSection.coe_add]; rfl]
  rw [slotInsertEndomorphism_add_left, add_apply]

theorem HasMoserTameBounds.inverseMetricDifferenceSlot
    (g : SmoothRiemannianMetric I M)
    (k : ℕ) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (slotInsertEndoCc (I := I) (M := M) g k
            (metricComparisonDifferenceEndomorphismField (I := I) g g₁)) := by
  obtain ⟨A, S, hwin⟩ := HasMoserTameBounds.sharpFlatEndomorphism (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨AI, SI, hI⟩ := HasMoserTameBounds.const (I := I) (M := M) g
    (slotInsertEndoCc (I := I) (M := M) g 0
      (metricComparisonEndomorphismField (I := I) (M := M) g g))
  refine ⟨fun n => (Module.finrank ℝ E : ℝ) ^ k * (2 * (A n + AI n)),
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ k) *
      Real.sqrt (2 * S ^ 2 + 2 * SI ^ 2), ?_⟩
  intro T g₁ P hpert
  have hdiff : slotInsertEndoCc (I := I) (M := M) g 0
      (metricComparisonDifferenceEndomorphismField (I := I) g g₁) =
      sharpFlatEndoCc (I := I) g g₁ -
        slotInsertEndoCc (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g g) := by
    rw [sharpFlatEndomorphism_slot_zero (I := I) (M := M) g g₁,
      metricComparisonEndomorphism_sub_decomposition (I := I) (M := M) g g₁,
      slotInsertEndomorphism_add (I := I) (M := M) g 0]
    abel
  refine HasMoserTameBounds.slotInsertEndomorphism (I := I) (M := M) k _ ?_
  rw [hdiff]
  exact HasMoserTameBounds.sub (I := I) (M := M) (hwin T g₁ P hpert) (hI T)

theorem HasMoserTameBounds.inverseMetricDifferenceCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (inverseMetricDifferenceSlotCoefficient (I := I) g g₁) := by
  obtain ⟨A, S, hwin⟩ := HasMoserTameBounds.inverseMetricDifferenceSlot (I := I) (M := M) g 1 hδ₀0 hδ₀
  refine ⟨A, S, fun T g₁ P hpert => ?_⟩
  rw [inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) (M := M) g g₁]
  exact hwin T g₁ P hpert

end Core

section Families

theorem HasMoserTameBounds.connectionDifferenceLowOrderOperator
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) := by
  obtain ⟨Q, Kop, hcl⟩ : ∃ Q Kop : SmoothCcTensor g 3 3,
      ∀ g₁ : SmoothRiemannianMetric I M,
        RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁ =
          ccOperatorFieldComp (I := I) (M := M) g 3 3 3 Q
            (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (slotInsertEndoCc (I := I) (M := M) g 2
                (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) Kop) :=
    ⟨_, _, fun _ => rfl⟩
  obtain ⟨AQ, SQ, hQ⟩ := HasMoserTameBounds.const (I := I) (M := M) g Q
  obtain ⟨AK, SK, hK⟩ := HasMoserTameBounds.const (I := I) (M := M) g Kop
  obtain ⟨AF, SF, hF⟩ :=
    HasMoserTameBounds.metricComparisonEndomorphismSlot (I := I) (M := M) g 2 hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 3 3 3
  refine ⟨fun n => C n * ((SF * SK) ^ 2 * AQ n +
      SQ ^ 2 * (C n * (SK ^ 2 * AF n + SF ^ 2 * AK n))),
    SQ * (SF * SK), ?_⟩
  intro T g₁ P hpert
  rw [hcl g₁]
  exact happ T AQ (fun n => C n * (SK ^ 2 * AF n + SF ^ 2 * AK n))
    SQ (SF * SK) _ _ (hQ T)
    (happ T AF AK SF SK _ _ (hF T g₁ P hpert) (hK T))

theorem HasMoserTameBounds.ricciConnectionPrincipalCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g g₁) := by
  obtain ⟨AC, SC, hCw⟩ := HasMoserTameBounds.connectionDifferenceLowOrderOperator (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨AP, SP, hP⟩ := HasMoserTameBounds.const (I := I) (M := M) g
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 4 4
  refine ⟨fun n => C n *
      ((Real.sqrt (Module.finrank ℝ E : ℝ) * SC) ^ 2 * AP n +
        SP ^ 2 * ((Module.finrank ℝ E : ℝ) * AC n)),
    SP * (Real.sqrt (Module.finrank ℝ E : ℝ) * SC), ?_⟩
  intro T g₁ P hpert
  rw [RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient]
  exact happ T AP (fun n => (Module.finrank ℝ E : ℝ) * AC n) SP
    (Real.sqrt (Module.finrank ℝ E : ℝ) * SC) _ _ (hP T)
    (HasMoserTameBounds.slotExtend (I := I) (M := M) (hCw T g₁ P hpert))

theorem HasMoserTameBounds.ricciConnectionDifferenceDerivativeMetricWeight
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight
            (I := I) (M := M) g g₁ T) := by
  obtain ⟨AF, SF, hF⟩ :=
    HasMoserTameBounds.metricComparisonEndomorphismSlot (I := I) (M := M) g 1 hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 0 2 2
  refine ⟨fun n => C n * (((Module.finrank ℝ E : ℝ) * δ₀) ^ 2 * AF n +
      SF ^ 2 * 1), SF * ((Module.finrank ℝ E : ℝ) * δ₀), ?_⟩
  intro T hTsup g₁ P hpert
  have hself := HasMoserTameBounds.reference (I := I) (M := M) hδ₀0 hTsup
  rw [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight]
  have happEq :
      operatorFieldApply (I := I) (M := M) g 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) T =
        ccOperatorFieldComp (I := I) (M := M) g 0 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) T :=
    (operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g 2 2
      (slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) T).symm
  rw [happEq]
  exact happ T AF (fun _ => 1) SF ((Module.finrank ℝ E : ℝ) * δ₀) _ _
    (hF T g₁ P hpert) hself

theorem HasMoserTameBounds.curvatureDecompositionMonomialCoefficient
    (g : SmoothRiemannianMetric I M)
    {A : ℕ → ℝ} {S : ℝ} :
    ∃ (A' : ℕ → ℝ) (S' : ℝ),
      ∀ (T Y : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4)),
        HasMoserTameBounds (I := I) (M := M) g T A S Y →
        HasMoserTameBounds (I := I) (M := M) g T A' S'
          (curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g
            (ccTensorUnitValueSection (I := I) (M := M) g Y)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g Y) σ) := by
  obtain ⟨AL, SL, hL⟩ := HasMoserTameBounds.const (I := I) (M := M) g
    (cometricDoublePairTraceCoefficient g g)
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 6 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set sfr : ℝ := Real.sqrt fr with hsfr_def
  refine ⟨fun n => C n *
      ((sfr * (sfr * (sfr * (sfr * S)))) ^ 2 * AL n +
        SL ^ 2 * (fr * (fr * (fr * (fr * A n))))),
    SL * (sfr * (sfr * (sfr * (sfr * S)))), ?_⟩
  intro T Y σ hY
  have hiter : slotExtendIter (I := I) (M := M) g 0 2 4 Y =
      DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 3 5
        (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 2 4
          (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 1 3
            (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 0 2 Y))) := rfl
  have hslots : HasMoserTameBounds (I := I) (M := M) g T
      (fun n => fr * (fr * (fr * (fr * A n))))
      (sfr * (sfr * (sfr * (sfr * S))))
      (slotExtendIter (I := I) (M := M) g 0 2 4 Y) := by
    rw [hiter]
    exact HasMoserTameBounds.slotExtend (I := I) (M := M)
      (HasMoserTameBounds.slotExtend (I := I) (M := M)
        (HasMoserTameBounds.slotExtend (I := I) (M := M)
          (HasMoserTameBounds.slotExtend (I := I) (M := M) hY)))
  dsimp only [curvatureDecompositionMonomialCoeffField]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialCoeffField_eq_pairTrace (I := I) (M := M) g g Y σ]
  exact happ T AL (fun n => fr * (fr * (fr * (fr * A n)))) SL
    (sfr * (sfr * (sfr * (sfr * S)))) _ _ (hL T)
    (HasMoserTameBounds.permuteCovariantSlots (I := I) (M := M) (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation σ) hslots)

theorem HasMoserTameBounds.ricciConnectionDifferenceDerivativeTransposedCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient
            (I := I) (M := M) g g₁ T) := by
  obtain ⟨AW, SW, hW⟩ :=
    HasMoserTameBounds.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨A', S', hmono⟩ :=
    HasMoserTameBounds.curvatureDecompositionMonomialCoefficient (I := I) (M := M) g (A := AW) (S := SW)
  refine ⟨fun n => 2 * (A' n + A' n),
    Real.sqrt (2 * S' ^ 2 + 2 * S' ^ 2), ?_⟩
  intro T hTsup g₁ P hpert
  rw [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient,
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial,
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial]
  exact HasMoserTameBounds.sub (I := I) (M := M)
    (hmono T _ ricciConnectionDifferenceDerivativeCyclicPermutation (hW T hTsup g₁ P hpert))
    (hmono T _ ricciConnectionDifferenceDerivativeFirstPairSwap (hW T hTsup g₁ P hpert))

theorem HasMoserTameBounds.ricciConnectionDifferenceTopOrderCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
            (I := I) (M := M) g g₁ T) := by
  obtain ⟨AT, ST, hT⟩ :=
    HasMoserTameBounds.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨AD, SD, hD⟩ := HasMoserTameBounds.ricciConnectionPrincipalCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 4 2
  refine ⟨fun n => C n * (SD ^ 2 * AT n + ST ^ 2 * AD n), ST * SD, ?_⟩
  intro T hTsup g₁ P hpert
  rw [RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient]
  exact happ T AT AD ST SD _ _ (hT T hTsup g₁ P hpert) (hD T g₁ P hpert)

theorem HasMoserTameBounds.deTurckMetricPrincipalDefectDifference
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g₁ -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) := by
  obtain ⟨AG, SG, hG⟩ := HasMoserTameBounds.inverseMetricDifferenceCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  refine ⟨fun n => principalDefectJetC (E := E) * AG n,
    Real.sqrt (principalDefectJetC (E := E)) * SG, ?_⟩
  intro T g₁ P hpert
  exact HasMoserTameBounds.of_pointwise_iteratedCovGrad_le principalDefectJetC_nonneg
    (principalDefect_riemannianFiberNormSq_le g g₁) (hG T g₁ P hpert)

end Families

section LieDecomposition

theorem HasMoserTameBounds.pureTrace (g : SmoothRiemannianMetric I M) (k : ℕ)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (pureTrace g g₁ k) := by
  obtain ⟨AD, SD, hD⟩ := HasMoserTameBounds.const (I := I) (M := M) g
    (DifferentialGeometry.Analysis.Spectral.pureTrace g g k)
  obtain ⟨AG, SG, hG⟩ := HasMoserTameBounds.inverseMetricDifferenceSlot (I := I) (M := M) g (k + 1) hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g (k + 2) (k + 2) k
  refine ⟨fun n => 2 * (C n * (SG ^ 2 * AD n + SD ^ 2 * AG n) + AD n),
    Real.sqrt (2 * (SD * SG) ^ 2 + 2 * SD ^ 2), ?_⟩
  intro T g₁ P hpert
  rw [pureTrace_split (I := I) (M := M) g g₁ k]
  exact HasMoserTameBounds.add (I := I) (M := M)
    (happ T AD AG SD SG _ _ (hD T) (hG T g₁ P hpert)) (hD T)

theorem HasMoserTameBounds.cometricDoublePairTraceCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (cometricDoublePairTraceCoefficient g g₁) := by
  obtain ⟨A2, S2, h2⟩ := HasMoserTameBounds.pureTrace (I := I) (M := M) g 2 hδ₀0 hδ₀
  obtain ⟨A4, S4, h4⟩ := HasMoserTameBounds.pureTrace (I := I) (M := M) g 4 hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 6 4 2
  refine ⟨fun n => C n * (S4 ^ 2 * A2 n + S2 ^ 2 * A4 n), S2 * S4, ?_⟩
  intro T g₁ P hpert
  rw [DifferentialGeometry.Analysis.Spectral.cometricDoublePairTraceCoefficient]
  exact happ T A2 A4 S2 S4 _ _ (h2 T g₁ P hpert) (h4 T g₁ P hpert)

theorem HasMoserTameBounds.movingMetricCurvatureDecompositionMonomialCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) {A : ℕ → ℝ} {S : ℝ} :
    ∃ (A' : ℕ → ℝ) (S' : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        ∀ (Y : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4)),
        HasMoserTameBounds (I := I) (M := M) g T A S Y →
        HasMoserTameBounds (I := I) (M := M) g T A' S'
          (curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g₁
            (ccTensorUnitValueSection (I := I) (M := M) g Y)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g Y) σ) := by
  obtain ⟨AL, SL, hL⟩ := HasMoserTameBounds.cometricDoublePairTraceCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 6 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set sfr : ℝ := Real.sqrt fr with hsfr_def
  refine ⟨fun n => C n *
      ((sfr * (sfr * (sfr * (sfr * S)))) ^ 2 * AL n +
        SL ^ 2 * (fr * (fr * (fr * (fr * A n))))),
    SL * (sfr * (sfr * (sfr * (sfr * S)))), ?_⟩
  intro T g₁ P hpert Y σ hY
  have hiter : slotExtendIter (I := I) (M := M) g 0 2 4 Y =
      DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 3 5
        (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 2 4
          (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 1 3
            (DifferentialGeometry.Analysis.Spectral.slotExtend (I := I) (M := M) g 0 2 Y))) := rfl
  have hslots : HasMoserTameBounds (I := I) (M := M) g T
      (fun n => fr * (fr * (fr * (fr * A n))))
      (sfr * (sfr * (sfr * (sfr * S))))
      (slotExtendIter (I := I) (M := M) g 0 2 4 Y) := by
    rw [hiter]
    exact HasMoserTameBounds.slotExtend (I := I) (M := M)
      (HasMoserTameBounds.slotExtend (I := I) (M := M)
        (HasMoserTameBounds.slotExtend (I := I) (M := M)
          (HasMoserTameBounds.slotExtend (I := I) (M := M) hY)))
  dsimp only [curvatureDecompositionMonomialCoeffField]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialCoeffField_eq_pairTrace (I := I) (M := M) g g₁ Y σ]
  exact happ T AL (fun n => fr * (fr * (fr * (fr * A n)))) SL
    (sfr * (sfr * (sfr * (sfr * S)))) _ _ (hL T g₁ P hpert)
    (HasMoserTameBounds.permuteCovariantSlots (I := I) (M := M) (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation σ) hslots)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricPerturbationPath_isControlledMetricPerturbation
    (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ₀ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ δ₀)
    (hδ_lt : δ < 1)
    (hδg : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (hTsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsControlledMetricPerturbation (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
      (convexPerturbation (I := I) g T 0 s) T δ₀ := by
  obtain ⟨hinner, hP⟩ := MetricPathCoefficient.radial_metric g T hδ_lt hδg hδZ hs
  simp only [convexPerturbation, smul_zero, zero_add]
  refine ⟨⟨δ, hδ0, hδ_le, hP⟩, hinner, fun x => ?_, fun n => ?_⟩
  · rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    exact (mul_le_of_le_one_left (riemannianFiberNormSq_nonneg g 0 2 x (T.toSection x))
      (by simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2)).trans (hTsup x)
  · exact MetricPathCoefficient.radial_jet_le hs le_rfl

theorem HasMoserTameBounds.lieDecomposition2 (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → δ < 1 →
        ∀ (hδg : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral.lieDecomposition2
            (I := I) (M := M) g T hδg hδZ s) := by
  obtain ⟨AY, SY, hY⟩ := HasMoserTameBounds.symmetrization (I := I) (M := M) g hδ₀0
  obtain ⟨AM, SM, hM⟩ :=
    HasMoserTameBounds.movingMetricCurvatureDecompositionMonomialCoefficient (I := I) (M := M) g hδ₀0 hδ₀ (A := AY) (S := SY)
  refine ⟨fun n => 2 * (2 * (AM n + AM n) + AM n),
    Real.sqrt (2 * Real.sqrt (2 * SM ^ 2 + 2 * SM ^ 2) ^ 2 + 2 * SM ^ 2), ?_⟩
  intro T hTsup δ hδ0 hδ_le hδ_lt hδg hδZ s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hpert :=
    metricPerturbationPath_isControlledMetricPerturbation (I := I) (M := M) g T hδ0 hδ_le hδ_lt hδg hδZ hTsup hs
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      HasMoserTameBounds (I := I) (M := M) g T AM SM
        (curvatureDecompositionMonomialCoeffField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
          (ccTensorUnitValueSection (I := I) (M := M) g
            (ccTensor02Symm (I := I) (M := M) g T))
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
            (ccTensor02Symm (I := I) (M := M) g T)) σ) :=
    fun σ => hM T _ _ hpert (ccTensor02Symm (I := I) (M := M) g T) σ (hY T hTsup)
  have hAM : ∀ n, 0 ≤ AM n :=
    fun n => HasMoserTameBounds.coefficient_nonneg (I := I) (M := M) (hmono ricciConnectionDifferenceDerivativeCyclicPermutation) n
  have hSM : 0 ≤ SM := (hmono ricciConnectionDifferenceDerivativeCyclicPermutation).1
  have hscal : ∀ i : Fin 3,
      HasMoserTameBounds (I := I) (M := M) g T AM SM
        (lieDecompositionEps i •
          curvatureDecompositionMonomialCoeffField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
            (ccTensorUnitValueSection (I := I) (M := M) g
              (ccTensor02Symm (I := I) (M := M) g T))
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
              (ccTensor02Symm (I := I) (M := M) g T)) (lieDecompositionQ i)) := by
    intro i
    have heps : |lieDecompositionEps i| ≤ (1 : ℝ) := by
      fin_cases i <;> simp [lieDecompositionEps]
    have heps2 : lieDecompositionEps i ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (lieDecompositionEps i), sq_abs (lieDecompositionEps i), heps]
    refine HasMoserTameBounds.mono (I := I) (M := M)
      (HasMoserTameBounds.smul (I := I) (M := M) (lieDecompositionEps i)
        (hmono (lieDecompositionQ i))) (fun n => ?_) ?_
    · nlinarith [hAM n]
    · nlinarith [hSM, abs_nonneg (lieDecompositionEps i)]
  rw [DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral.lieDecomposition2,
    deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight,
    Fin.sum_univ_three]
  have hsum := HasMoserTameBounds.add (I := I) (M := M)
    (HasMoserTameBounds.add (I := I) (M := M) (hscal 0) (hscal 1)) (hscal 2)
  refine HasMoserTameBounds.mono (I := I) (M := M)
    (HasMoserTameBounds.smul (I := I) (M := M) s hsum) (fun n => ?_) ?_
  · have hs2 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [hAM n]
  · have habs : |s| = s := abs_of_nonneg hs0
    rw [habs]
    nlinarith [Real.sqrt_nonneg
      (2 * Real.sqrt (2 * SM ^ 2 + 2 * SM ^ 2) ^ 2 + 2 * SM ^ 2)]

end LieDecomposition

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry
