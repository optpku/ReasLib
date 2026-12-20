/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Path.PrincipalDefect
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CurvatureMonomialJetBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.AlgebraicThirdOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorThirdOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.CurvatureBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.RicciTopOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.Morrey

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem symm_self
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2)
    (hS : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g S x u v =
        ccTensorBilin (I := I) g S x v u) :
    ccTensor02Symm (I := I) (M := M) g S = S := by
  have hswap :
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) S = S := by
    refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
    rw [domDomCongrSection_unitModel]
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hv : ∀ u w : TangentSpace I x,
        unitModel (I := I) (M := M) g 2 S x ![u, w] =
          unitModel (I := I) (M := M) g 2 S x ![w, u] := by
      intro u w
      rw [unitModel_eq_ccTensorBilin (I := I) (M := M) g S x u w,
        unitModel_eq_ccTensorBilin (I := I) (M := M) g S x w u]
      exact hS x u w
    have hveta :
        (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] := by
      funext i
      fin_cases i <;> rfl
    have hveta' : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hveta]
    conv_rhs => rw [hveta']
    exact hv (v 1) (v 0)
  have htwo : S + S = (2 : ℝ) • S := (two_smul ℝ S).symm
  unfold ccTensor02Symm
  rw [hswap, htwo, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem full_slot_pointwise
    (g gm : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w)
    {delta : ℝ} (hdelta_le : delta ≤ 1 / 3) (hdelta0 : 0 ≤ delta)
    (hP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta)
    (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (q + 1) (q + 1) x
        ((slotInsertEndoCc (I := I) (M := M) g q
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ q *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          (1 / (1 - (1 / 3 : ℝ))) ^ 2) := by
  have hsharp := riemannianFiberNormSq_sharpFlatEndoCc_le_of_lt_one
    (I := I) (M := M) g (δ₀ := (1 : ℝ) / 3)
    (by norm_num) gm P htie hdelta_le hdelta0 hP x
  have hslot := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
    (I := I) (M := M) g q
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 x
  simp only [iteratedCovGrad_zero, Nat.add_zero] at hslot
  rw [show slotInsertEndoCc (I := I) (M := M) g 0
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) =
        sharpFlatEndoCc (I := I) g gm from
      (sharpFlatEndoCc_eq_slotInsert g gm).symm] at hslot
  exact hslot.trans (mul_le_mul_of_nonneg_left hsharp (by positivity))

/-- A single H² radius and uniform H³ estimates for all trace ranks
up to the prescribed order. The background trace is parallel. -/
theorem pureTrace_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (m : ℕ) :
    ∃ rho Cp Cj : ℝ, 0 < rho ∧ 0 ≤ Cp ∧ 0 ≤ Cj ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (P : SmoothCcTensor g 0 2) (gm : SmoothRiemannianMetric I M)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rho →
          (∀ (y : M) (v w : TangentSpace I y),
            gm.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g P y v w) →
          let N := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
          ∀ p : ℕ, p ≤ m →
            (∀ x : M, riemannianFiberNormSq g (p + 2) p x
              ((pureTrace g gm p).toSection x) ≤ Cp ^ 2) ∧
            covariantJetNormSq g 3 (pureTrace g gm p) ≤ (Cj * (1 + N)) ^ 2 := by
  obtain ⟨rho, Cf, hrho, hCf, hfull⟩ :=
    fullRaised_h3_uniform (I := I) (M := M) hDim gBase hΛ
  let n : ℝ := Module.finrank ℝ E
  let B := n ^ 2 * (1 / (1 - (1 / 3 : ℝ))) ^ 2
  have hn : 1 ≤ n := by unfold n; rw [hDim]; norm_num
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨rho, Real.sqrt (n * (n ^ (m + 1) * B)), Real.sqrt (n * n ^ m) * Cf,
    hrho, Real.sqrt_nonneg _, by positivity, ?_⟩
  intro g hEq hjet P gm delta hdelta_le hdelta0 hP hP2 htie N p hp
  let F := metricComparisonEndomorphismField g gm
  rw [pureTrace_eq_trace_fullRaised g gm p]
  constructor
  · intro x
    rw [Real.sq_sqrt (by positivity)]
    refine (riemannianFiberNormSq_iteratedCovGrad_trace_comp_le g (p := p) _ 0 x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (full_slot_pointwise g gm P htie hdelta_le hdelta0 hP (p + 1) x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (Nat.succ_le_succ hp)) hB)
  · have hslot := covariantJetNormSq_slotInsertEndoCc_add_le g 1 p 3 F
    rw [Nat.add_comm 1 p] at hslot
    refine (covariantJetNormSq_trace_comp_le g (p := p) _ 3).trans ?_
    rw [mul_assoc (Real.sqrt _), mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left (hslot.trans ?_) (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ hn hp) (hfull g hEq hjet P gm hP2 htie).2
      (covariantJetNormSq_nonneg _ _) (by positivity)

theorem cometricDoublePairTraceCoefficient_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho Cp Cj : ℝ, 0 < rho ∧ 0 ≤ Cp ∧ 0 ≤ Cj ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (P : SmoothCcTensor g 0 2) (gm : SmoothRiemannianMetric I M)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rho →
          (∀ (y : M) (v w : TangentSpace I y),
            gm.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g P y v w) →
          let N := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 6 2 x
              ((cometricDoublePairTraceCoefficient g gm).toSection x) ≤ Cp ^ 2) ∧
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 6 2 j
              (cometricDoublePairTraceCoefficient g gm)‖ ^ 2) ≤
                (Cj * (1 + N)) ^ 2 := by
  obtain ⟨rho, Ct, Cj, hrho, hCt, hCj, htrace⟩ :=
    pureTrace_h3_uniform (I := I) (M := M) hDim gBase hΛ 4
  obtain ⟨Ca, hCa, happ⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 6 4 2
  let K : ℝ := 2 * Ca * Ct ^ 2 * Cj ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨rho, Ct ^ 2, Real.sqrt K, hrho, sq_nonneg _,
    Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet P gm delta hdelta_le hdelta0 hP hP2 htie
  dsimp only
  have h := htrace g hEq hjet P gm hdelta_le hdelta0 hP hP2 htie
  obtain ⟨h2pt, h2jet⟩ := h 2 (by decide)
  obtain ⟨h4pt, h4jet⟩ := h 4 le_rfl
  let T2 : SmoothCcTensor g 4 2 := pureTrace g gm 2
  let T4 : SmoothCcTensor g 6 4 := pureTrace g gm 4
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
  have hcomp (x : M) :
      riemannianFiberNormSq (I := I) (M := M) g 6 2 x
          ((ccOperatorFieldComp (I := I) (M := M) g 6 4 2 T2 T4).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x (T2.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 6 4 x (T4.toSection x) := by
    simpa only [operatorFieldComposition_toSection] using
      riemannianFiberNormSq_compRS_le_mul
        (I := I) (M := M) g 6 4 2 x (T2.toSection x) (T4.toSection x)
  have hpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 6 2 x
        ((cometricDoublePairTraceCoefficient g gm).toSection x) ≤ (Ct ^ 2) ^ 2 := by
    intro x
    rw [cometricDoublePairTraceCoefficient]
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 4 2 x (T2.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 6 4 x (T4.toSection x) :=
        hcomp x
      _ ≤ Ct ^ 2 * Ct ^ 2 := mul_le_mul (h2pt x) (h4pt x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 6 4 x _)
        (sq_nonneg Ct)
      _ = (Ct ^ 2) ^ 2 := by ring
  have hraw := happ g hEq T2 T4 Ct Ct hCt hCt h2pt h4pt
  have hjetPair : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 6 2 j
        (cometricDoublePairTraceCoefficient g gm)‖ ^ 2) ≤
      K * (1 + N) ^ 2 := by
    rw [cometricDoublePairTraceCoefficient]
    refine hraw.trans ?_
    calc
      Ca * (Ct ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j T2‖ ^ 2) +
        Ct ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 6 4 j T4‖ ^ 2)) ≤
        Ca * (Ct ^ 2 * (Cj * (1 + N)) ^ 2 +
          Ct ^ 2 * (Cj * (1 + N)) ^ 2) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left h2jet (sq_nonneg Ct))
                (mul_le_mul_of_nonneg_left h4jet (sq_nonneg Ct))) hCa
      _ = K * (1 + N) ^ 2 := by dsimp only [K]; ring
  refine ⟨hpoint, ?_⟩
  calc
    _ ≤ K * (1 + N) ^ 2 := hjetPair
    _ = (Real.sqrt K * (1 + N)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]

theorem ricciConnectionPrincipalCoefficient_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho Cp Cj : ℝ, 0 < rho ∧ 0 ≤ Cp ∧ 0 ≤ Cj ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (P : SmoothCcTensor g 0 2) (gm : SmoothRiemannianMetric I M)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rho →
          (∀ (y : M) (v w : TangentSpace I y),
            gm.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g P y v w) →
          let N := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 4 4 x
              ((RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) ≤
                Cp ^ 2) ∧
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 4 j
              (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)‖ ^ 2) ≤
                (Cj * (1 + N)) ^ 2 := by
  classical
  obtain ⟨rho, Cf, hrho, hCf, hfull⟩ :=
    fullRaised_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Kp, hKp, hpoint⟩ :=
    RicciDeTurckLowOrder.exists_uniform_riemannianFiberNormSq_ricciConnectionPrincipalCoefficient_le (I := I) (M := M)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨rho, Real.sqrt Kp, 3 / 2 * n * Cf, hrho,
    Real.sqrt_nonneg _, by positivity, ?_⟩
  intro g hEq hjet P gm delta hdelta_le hdelta0 hdelta hP2 htie
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
  obtain ⟨_, hfullJet⟩ := hfull g hEq hjet P gm hP2 htie
  let F := metricComparisonEndomorphismField (I := I) (M := M) g gm
  let E1 : SmoothCcTensor g 3 3 :=
    slotInsertEndoCc (I := I) (M := M) g 2 F
  have hE1 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 3 3 j E1‖ ^ 2) ≤
        n * (Cf * (1 + N)) ^ 2 := by
    simpa only [E1, F, n, N, pow_one] using
      covariantJetNormSq_slotInsertEndoCc_add_le g 1 1 3
        (metricComparisonEndomorphismField (I := I) (M := M) g gm) |>.trans
          (mul_le_mul_of_nonneg_left hfullJet (pow_nonneg hn _))
  constructor
  · intro x
    simpa only [Real.sq_sqrt hKp] using hpoint g gm P hdelta_le hdelta0 hdelta htie x
  · change covariantJetNormSq g 3
      (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient g gm) ≤ _
    rw [RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient, covariantJetNormSq_comp_permCoeff]
    refine (covariantJetNormSq_slotExtend_le g 3 3 _).trans ?_
    have hconn := (RicciDeTurckLowOrder.covariantJetNormSq_connectionDifferenceKernel_le g 3 E1).trans
      (mul_le_mul_of_nonneg_left hE1 (by norm_num))
    refine (mul_le_mul_of_nonneg_left hconn hn).trans_eq ?_
    unfold N
    ring

theorem lie_second_order_expansion_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2)
          (_hT : ∀ (x : M) (u v : TangentSpace I x),
            ccTensorBilin (I := I) g T x u v =
              ccTensorBilin (I := I) g T x v u)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) delta)
            (hdeltaZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) delta),
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
          ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 2 j
              (lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a)‖ ^ 2) ≤
            (C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨rhoP, Cp, Cj, hrhoP, hCp, hCj, hpair⟩ :=
    cometricDoublePairTraceCoefficient_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Ca, hCa, happ⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 4 6 2
  obtain ⟨Cmor, hCmor, hmor⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hΛ 0 2
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  let C2 : ℝ := hs2FibreActionC Cmor Kcurv.rankTwo
  let C3 : ℝ := h3CovsumC Kcurv.rankTwo Kcurv.rankThree
  let n4 : ℝ := (Module.finrank ℝ E : ℝ) ^ 4
  let Km : ℝ := Ca * (4 * (n4 * C2 ^ 2) * Cj ^ 2 + Cp ^ 2 *
    (n4 * C3 ^ 2))
  let Ksum : ℝ := 9 * Km
  have hC2 : 0 ≤ C2 := by
    dsimp only [C2]
    exact hs2FibreAct_nonneg hCmor _
  have hC3 : 0 ≤ C3 := by
    dsimp only [C3]
    exact h3CovsumC_nonneg _ _
  have hn4 : 0 ≤ n4 := by dsimp only [n4]; positivity
  have hKm : 0 ≤ Km := by dsimp only [Km]; positivity
  have hKsum : 0 ≤ Ksum := mul_nonneg (by norm_num) hKm
  refine ⟨min rhoP 1, Real.sqrt Ksum, lt_min hrhoP (by norm_num),
    Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet T _hT delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let P : SmoothCcTensor g 0 2 := a • T
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  have hx : 0 ≤ x := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hx1 : x ≤ 1 := hT2.trans (min_le_right _ _)
  have hxrho : x ≤ rhoP := hT2.trans (min_le_left _ _)
  have hxN : x ≤ N := by
    dsimp only [x, N]
    exact ccToHs_norm_mono
      (I := I) (M := M) g 2 (by norm_num) T
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have ha0 : 0 ≤ a := ha.1
  have hP2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rhoP := by
    rw [show P = a • T from rfl, ccTensorToHs_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_left hx ha.2).trans hxrho
  have hP3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖ ≤ N := by
    rw [show P = a • T from rfl, ccTensorToHs_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_of_le_one_left hN ha.2
  have hdeltaP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta := by
    have h := DifferentialGeometry.PDE.DeTurck.RicciLinearization.convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T 0 hdelta hdeltaZ ha.1 ha.2
    have hscalar : (1 - a) * delta + a * delta = delta := by ring
    rw [hscalar] at h
    simpa only [P, convexPerturbation, smul_zero, zero_add] using h
  have hmem : a ∈ DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPathDomain delta delta :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.Icc_subset_metricPerturbationPathDomain
      (lt_of_le_of_lt hdelta_le (by norm_num))
      (lt_of_le_of_lt hdelta_le (by norm_num)) ha
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa only [gm, P, convexPerturbation, smul_zero, zero_add] using
      DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hdelta hdeltaZ hmem y v w
  obtain ⟨hpairPt, hpairJet⟩ :=
    hpair g hEq hjet P gm hdelta_le hdelta0 hdeltaP hP2 htie
  have hpairJetN : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 6 2 j
        (cometricDoublePairTraceCoefficient g gm)‖ ^ 2) ≤
      (Cj * (1 + N)) ^ 2 := by
    exact hpairJet.trans
      (pow_le_pow_left₀ (mul_nonneg hCj (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hCj) 2)
  obtain ⟨hact2, hact3⟩ := hKcurv.bounds g hEq hjet
  have hmor' : ∀ (S : SmoothCcTensor g 0 2) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y (S.toSection y) ≤
        Cmor ^ 2 * ∑ a ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 2 a S‖ ^ 2 := by
    intro S y
    rw [hDim]
    norm_num
    exact hmor g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) S y
  have hTpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y (T.toSection y) ≤
        (C2 * x) ^ 2 := by
    intro y
    simpa only [C2, x, mul_pow] using
      hs2_fiber_sq_action (I := I) (M := M) hDim g hact2 hmor' T y
  have hTjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ (C3 * N) ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
      _ ≤ (C3 * N) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg _)
        (by simpa only [C3, N] using
          covsum_hs_three (I := I) (M := M) g 2 hact2 hact3 T) 2
  let V : Fin 3 → SmoothCcTensor g 4 2 := fun i =>
    curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gm
      (ccTensorUnitValueSection (I := I) (M := M) g T)
      (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g T)
      (lieDecompositionQ i)
  let U : Fin 3 → SmoothCcTensor g 4 2 := fun i => lieDecompositionEps i • V i
  have hmono (i : Fin 3) : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j (V i)‖ ^ 2) ≤ Km * N ^ 2 := by
    let W : SmoothCcTensor g 4 6 :=
      permutedSlotExtension g 0 2 4
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation (lieDecompositionQ i)) T
    have hWpt : ∀ y : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 6 y
          (W.toSection y) ≤ (Real.sqrt n4 * (C2 * x)) ^ 2 := by
      intro y
      refine (riemannianFiberNormSq_iteratedCovGrad_permutedSlotExtension_le g 0 2 4
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation (lieDecompositionQ i)) T 0 y).trans ?_
      rw [mul_pow, Real.sq_sqrt hn4]
      exact mul_le_mul_of_nonneg_left (hTpt y) hn4
    have hWjet : (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 6 j W‖ ^ 2) ≤
        n4 * (C3 * N) ^ 2 := by
      refine (covariantJetNormSq_permutedSlotExtension_le g 0 2 4 3
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation (lieDecompositionQ i)) T).trans ?_
      exact mul_le_mul_of_nonneg_left hTjet hn4
    have happRaw := happ g hEq
      (cometricDoublePairTraceCoefficient g gm) W Cp
      (Real.sqrt n4 * (C2 * x)) hCp
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC2 hx))
      hpairPt hWpt
    dsimp only [V]
    dsimp only [curvatureDecompositionMonomialCoeffField]
    rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialCoeffField_eq_pairTrace]
    change (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j
        (ccOperatorFieldComp (I := I) (M := M) g 4 6 2
          (cometricDoublePairTraceCoefficient g gm) W)‖ ^ 2) ≤ _
    refine happRaw.trans ?_
    rw [mul_pow, Real.sq_sqrt hn4]
    have hxP : x * (1 + N) ≤ 2 * N := by
      have hxn : x * N ≤ N := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1 hN
      nlinarith
    have hxPsq : x ^ 2 * (1 + N) ^ 2 ≤ 4 * N ^ 2 := by
      have hs := pow_le_pow_left₀ (mul_nonneg hx (by positivity)) hxP 2
      nlinarith
    calc
      Ca * ((n4 * (C2 * x) ^ 2) *
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 6 2 j
              (cometricDoublePairTraceCoefficient g gm)‖ ^ 2) +
        Cp ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 6 j W‖ ^ 2)) ≤
        Ca * ((n4 * (C2 * x) ^ 2) * (Cj * (1 + N)) ^ 2 +
          Cp ^ 2 * (n4 * (C3 * N) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hpairJetN
                  (mul_nonneg hn4 (sq_nonneg _)))
                (mul_le_mul_of_nonneg_left hWjet (sq_nonneg Cp))) hCa
      _ ≤ Km * N ^ 2 := by
        dsimp only [Km]
        conv_rhs => rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCa
        have hfirst :
            (n4 * (C2 * x) ^ 2) * (Cj * (1 + N)) ^ 2 ≤
              (n4 * C2 ^ 2 * Cj ^ 2) * (4 * N ^ 2) := by
          calc
            _ = (n4 * C2 ^ 2 * Cj ^ 2) *
                (x ^ 2 * (1 + N) ^ 2) := by ring
            _ ≤ (n4 * C2 ^ 2 * Cj ^ 2) * (4 * N ^ 2) :=
              mul_le_mul_of_nonneg_left hxPsq
                (mul_nonneg (mul_nonneg hn4 (sq_nonneg C2)) (sq_nonneg Cj))
        calc
          (n4 * (C2 * x) ^ 2) * (Cj * (1 + N)) ^ 2 +
              Cp ^ 2 * (n4 * (C3 * N) ^ 2) ≤
            (n4 * C2 ^ 2 * Cj ^ 2) * (4 * N ^ 2) +
              (Cp ^ 2 * (n4 * C3 ^ 2)) * N ^ 2 := by
                exact add_le_add hfirst (by ring_nf; exact le_rfl)
          _ = (4 * (n4 * C2 ^ 2) * Cj ^ 2 + Cp ^ 2 *
              (n4 * C3 ^ 2)) * N ^ 2 := by ring
  have hU (i : Fin 3) : covariantJetNormSq g 3 (U i) ≤ Km * N ^ 2 := by
    rw [show U i = lieDecompositionEps i • V i from rfl, covariantJetNormSq_smul]
    have heps : lieDecompositionEps i ^ 2 = (1 : ℝ) := by
      fin_cases i <;> norm_num [lieDecompositionEps]
    rw [heps, one_mul]
    exact hmono i
  have hsum := covariantJetNormSq_sum_le_card_sq g 3 Finset.univ U fun i _ => hU i
  have hdecomposition : lieDecomposition2 g T hdelta hdeltaZ a = a • ∑ i, U i := by
    rw [lieDecomposition2, deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight]
    simp only [U, V, gm, symm_self g T _hT]
  change covariantJetNormSq g 3 (lieDecomposition2 g T hdelta hdeltaZ a) ≤ _
  rw [hdecomposition, covariantJetNormSq_smul]
  refine (mul_le_of_le_one_left (covariantJetNormSq_nonneg g _) ha2).trans (hsum.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt hKsum, Finset.card_univ, Fintype.card_fin]
  unfold Ksum
  norm_num
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem ricciConnectionDifferenceDerivativeMetricWeight_h3_of_metricComparison
    (g : SmoothRiemannianMetric I M)
    (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (x N Fq C2 C3 Cf Cw : ℝ)
    (hFq : 0 ≤ Fq) (hC2 : 0 ≤ C2) (hCw : 0 ≤ Cw) (hx : 0 ≤ x)
    (hFpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 y
        ((slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection y) ≤ Fq)
    (hFjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gm))‖ ^ 2) ≤
            (Cf * (1 + N)) ^ 2)
    (hTpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y (T.toSection y) ≤
        (C2 * x) ^ 2)
    (hTjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ (C3 * N) ^ 2)
    (hxPsq : x ^ 2 * (1 + N) ^ 2 ≤ 4 * N ^ 2)
    (happW : ∀ (Φ : SmoothCcTensor g 2 2) (W : SmoothCcTensor g 0 2)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 2 2 y
        (Φ.toSection y) ≤ A ^ 2) →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 y
        (W.toSection y) ≤ B ^ 2) →
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 0 2 j
          (ccOperatorFieldComp (I := I) (M := M) g 0 2 2 Φ W)‖ ^ 2) ≤
        Cw * (B ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 2 2 j Φ‖ ^ 2) +
          A ^ 2 * (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2))) :
    let Kw := Cw * (4 * C2 ^ 2 * Cf ^ 2 + Fq * C3 ^ 2)
    (∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T).toSection y) ≤
          (Real.sqrt Fq * (C2 * x)) ^ 2) ∧
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 0 2 j
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T)‖ ^ 2) ≤
            Kw * N ^ 2 := by
  let F : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)
  let Kw : ℝ := Cw * (4 * C2 ^ 2 * Cf ^ 2 + Fq * C3 ^ 2)
  constructor
  · intro y
    have hc := riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 0 2 2 y (F.toSection y) (T.toSection y)
    rw [← operatorFieldComposition_toSection] at hc
    have hm := mul_le_mul (hFpt y) (hTpt y)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 y _)
      hFq
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 2 2 y (F.toSection y) *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 y (T.toSection y) := by
        simpa only [F, RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight,
          operatorFieldComposition_zero_eq_operatorFieldApply] using hc
      _ ≤ Fq * (C2 * x) ^ 2 := hm
      _ = (Real.sqrt Fq * (C2 * x)) ^ 2 := by
        calc
          Fq * (C2 * x) ^ 2 = Real.sqrt Fq ^ 2 * (C2 * x) ^ 2 := by
            rw [Real.sq_sqrt hFq]
          _ = _ := by ring
  · have hr := happW F T (Real.sqrt Fq) (C2 * x)
      (Real.sqrt_nonneg _) (mul_nonneg hC2 hx)
      (fun y => by simpa only [Real.sq_sqrt hFq] using hFpt y) hTpt
    change (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j
        (ccOperatorFieldComp (I := I) (M := M) g 0 2 2 F T)‖ ^ 2) ≤ Kw * N ^ 2
    refine hr.trans ?_
    calc
      Cw * ((C2 * x) ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 2 2 j F‖ ^ 2) +
        Real.sqrt Fq ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) ≤
        Cw * ((C2 * x) ^ 2 * (Cf * (1 + N)) ^ 2 +
          Fq * (C3 * N) ^ 2) := by
            rw [Real.sq_sqrt hFq]
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hFjet (sq_nonneg _))
                (mul_le_mul_of_nonneg_left hTjet hFq)) hCw
      _ ≤ Kw * N ^ 2 := by
        dsimp only [Kw]
        conv_rhs => rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCw
        calc
          (C2 * x) ^ 2 * (Cf * (1 + N)) ^ 2 + Fq * (C3 * N) ^ 2 ≤
              (4 * C2 ^ 2 * Cf ^ 2) * N ^ 2 +
                (Fq * C3 ^ 2) * N ^ 2 := by
            exact add_le_add
              (by
                calc
                  _ = (C2 ^ 2 * Cf ^ 2) * (x ^ 2 * (1 + N) ^ 2) := by ring
                  _ ≤ (C2 ^ 2 * Cf ^ 2) * (4 * N ^ 2) :=
                    mul_le_mul_of_nonneg_left hxPsq
                      (mul_nonneg (sq_nonneg C2) (sq_nonneg Cf))
                  _ = (4 * C2 ^ 2 * Cf ^ 2) * N ^ 2 := by ring)
              (by ring_nf; exact le_rfl)
          _ = (4 * C2 ^ 2 * Cf ^ 2 + Fq * C3 ^ 2) * N ^ 2 := by ring

theorem ricciConnectionDifferenceDerivativeTransposedCoefficient_h3_of_metricWeight
    (g : SmoothRiemannianMetric I M)
    (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (x N n4 Fq C2 Kw Qp Qj Cm : ℝ)
    (hn4 : 0 ≤ n4) (hn4eq : (Module.finrank ℝ E : ℝ) ^ 4 = n4)
    (hFq : 0 ≤ Fq) (hC2 : 0 ≤ C2) (hQp : 0 ≤ Qp) (hCm : 0 ≤ Cm)
    (hx : 0 ≤ x) (hxN : x ≤ N)
    (hpairPt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 6 2 y
        ((cometricDoublePairTraceCoefficient g g).toSection y) ≤ Qp ^ 2)
    (hpairJet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 6 2 j
        (cometricDoublePairTraceCoefficient g g)‖ ^ 2) ≤ Qj ^ 2)
    (hWpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T).toSection y) ≤
          (Real.sqrt Fq * (C2 * x)) ^ 2)
    (hWjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kw * N ^ 2)
    (happM : ∀ (Φ : SmoothCcTensor g 6 2) (W : SmoothCcTensor g 4 6)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 6 2 y
        (Φ.toSection y) ≤ A ^ 2) →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 4 6 y
        (W.toSection y) ≤ B ^ 2) →
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j
          (ccOperatorFieldComp (I := I) (M := M) g 4 6 2 Φ W)‖ ^ 2) ≤
        Cm * (B ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 6 2 j Φ‖ ^ 2) +
          A ^ 2 * (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 6 j W‖ ^ 2))) :
    let Wp := Fq * C2 ^ 2
    let Km := Cm * (n4 * Wp * Qj ^ 2 + Qp ^ 2 * (n4 * Kw))
    let Mp := Qp ^ 2 * (n4 * Wp)
    (∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection y) ≤
          (4 * Mp) * x ^ 2) ∧
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
            (4 * Km) * N ^ 2 := by
  classical
  let W : SmoothCcTensor g 0 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T
  let Wp : ℝ := Fq * C2 ^ 2
  let Km : ℝ := Cm * (n4 * Wp * Qj ^ 2 + Qp ^ 2 * (n4 * Kw))
  let Mp : ℝ := Qp ^ 2 * (n4 * Wp)
  have hWp : 0 ≤ Wp := by dsimp only [Wp]; positivity
  let V : Equiv.Perm (Fin 4) → SmoothCcTensor g 4 2 := fun e =>
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial (I := I) (M := M) g gm T e
  let Z : Equiv.Perm (Fin 4) → SmoothCcTensor g 4 6 := fun e =>
    permutedSlotExtension g 0 2 4 (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation e) W
  have hZpt (e : Equiv.Perm (Fin 4)) : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 6 y ((Z e).toSection y) ≤
        (Real.sqrt n4 * (Real.sqrt Fq * (C2 * x))) ^ 2 := by
    intro y
    refine (riemannianFiberNormSq_iteratedCovGrad_permutedSlotExtension_le g 0 2 4
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation e) W 0 y).trans ?_
    rw [hn4eq, mul_pow, Real.sq_sqrt hn4]
    exact mul_le_mul_of_nonneg_left (hWpt y) hn4
  have hZjet (e : Equiv.Perm (Fin 4)) : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 6 j (Z e)‖ ^ 2) ≤ n4 * (Kw * N ^ 2) := by
    refine (covariantJetNormSq_permutedSlotExtension_le g 0 2 4 3
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialPairTracePermutation e) W).trans ?_
    rw [hn4eq]
    exact mul_le_mul_of_nonneg_left hWjet hn4
  have hVeq (e : Equiv.Perm (Fin 4)) :
      V e = ccOperatorFieldComp (I := I) (M := M) g 4 6 2
        (cometricDoublePairTraceCoefficient g g) (Z e) := by
    dsimp only [V, Z, W, RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial,
      RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight]
    dsimp only [curvatureDecompositionMonomialCoeffField]
    rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureActionMonomialCoeffField_eq_pairTrace]
    rfl
  have hVpt (e : Equiv.Perm (Fin 4)) : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 y ((V e).toSection y) ≤
        Mp * x ^ 2 := by
    intro y
    have hc := riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 4 6 2 y
        ((cometricDoublePairTraceCoefficient g g).toSection y) ((Z e).toSection y)
    rw [hVeq e]
    have hc' := (by simpa only [operatorFieldComposition_toSection] using hc)
    refine hc'.trans ?_
    refine (mul_le_mul (hpairPt y) (hZpt e y)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 6 y _)
      (sq_nonneg Qp)).trans ?_
    rw [mul_pow, Real.sq_sqrt hn4, mul_pow, Real.sq_sqrt hFq]
    dsimp only [Mp, Wp]
    ring_nf
    exact le_rfl
  have hVjet (e : Equiv.Perm (Fin 4)) : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j (V e)‖ ^ 2) ≤ Km * N ^ 2 := by
    rw [hVeq e]
    refine (happM (cometricDoublePairTraceCoefficient g g) (Z e)
      Qp (Real.sqrt n4 * (Real.sqrt Fq * (C2 * x))) hQp
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC2 hx)))
      hpairPt (hZpt e)).trans ?_
    have hlead :
        (Real.sqrt n4 * (Real.sqrt Fq * (C2 * x))) ^ 2 *
            (∑ j ∈ Finset.range 4,
              ‖iteratedCovGrad (I := I) g 6 2 j
                (cometricDoublePairTraceCoefficient g g)‖ ^ 2) ≤
          (n4 * Wp * x ^ 2) * Qj ^ 2 := by
      calc
        _ = (n4 * Wp * x ^ 2) * (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 6 2 j
              (cometricDoublePairTraceCoefficient g g)‖ ^ 2) := by
                rw [mul_pow, Real.sq_sqrt hn4, mul_pow, Real.sq_sqrt hFq]
                dsimp only [Wp]
                ring
        _ ≤ (n4 * Wp * x ^ 2) * Qj ^ 2 :=
          mul_le_mul_of_nonneg_left hpairJet
            (mul_nonneg (mul_nonneg hn4 hWp) (sq_nonneg x))
    calc
      Cm * (((Real.sqrt n4 * (Real.sqrt Fq * (C2 * x))) ^ 2) *
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 6 2 j
              (cometricDoublePairTraceCoefficient g g)‖ ^ 2) +
        Qp ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 6 j (Z e)‖ ^ 2)) ≤
        Cm * ((n4 * Wp * x ^ 2) * Qj ^ 2 +
          Qp ^ 2 * (n4 * (Kw * N ^ 2))) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add hlead
                (mul_le_mul_of_nonneg_left (hZjet e) (sq_nonneg Qp))) hCm
      _ ≤ Km * N ^ 2 := by
        dsimp only [Km]
        conv_rhs => rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCm
        calc
          (n4 * Wp * x ^ 2) * Qj ^ 2 + Qp ^ 2 * (n4 * (Kw * N ^ 2)) ≤
            (n4 * Wp * Qj ^ 2) * N ^ 2 +
              (Qp ^ 2 * (n4 * Kw)) * N ^ 2 := by
                exact add_le_add
                  (by
                    calc
                      _ = (n4 * Wp * Qj ^ 2) * x ^ 2 := by ring
                      _ ≤ (n4 * Wp * Qj ^ 2) * N ^ 2 :=
                        mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ hx hxN 2) (by positivity))
                  (by ring_nf; exact le_rfl)
          _ = (n4 * Wp * Qj ^ 2 + Qp ^ 2 * (n4 * Kw)) * N ^ 2 := by ring
  have htransEq : RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T =
      V RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation - V RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rfl
  constructor
  · intro y
    rw [htransEq, SmoothCcTensor.toSection_sub]
    refine (riemannianFiberNormSq_sub_le (I := I) (M := M) g 4 2 y _ _).trans ?_
    calc
      2 * riemannianFiberNormSq (I := I) (M := M) g 4 2 y
          ((V RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation).toSection y) +
        2 * riemannianFiberNormSq (I := I) (M := M) g 4 2 y
          ((V RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap).toSection y) ≤
        2 * (Mp * x ^ 2) + 2 * (Mp * x ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hVpt RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeCyclicPermutation y) (by norm_num))
            (mul_le_mul_of_nonneg_left (hVpt RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap y) (by norm_num))
      _ = (4 * Mp) * x ^ 2 := by ring
  · rw [htransEq]
    refine (covariantJetNormSq_sub_le g 3 _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (hVjet _) (hVjet _)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    ring

omit [BoundarylessManifold I M] in
theorem ricciConnectionDifferenceTopOrderCoefficient_h3_of_transposed_and_principal
    (g : SmoothRiemannianMetric I M)
    (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (x N Dp Dj Kt Tp Cr : ℝ)
    (hDp : 0 ≤ Dp) (hTp : 0 ≤ Tp) (hCr : 0 ≤ Cr)
    (hx : 0 ≤ x) (hxPsq : x ^ 2 * (1 + N) ^ 2 ≤ 4 * N ^ 2)
    (htransPt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection y) ≤
          Tp * x ^ 2)
    (htransJet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kt * N ^ 2)
    (hdagPt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 4 y
        ((RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection y) ≤
          Dp ^ 2)
    (hdagJet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 4 j
        (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)‖ ^ 2) ≤
          (Dj * (1 + N)) ^ 2)
    (happR : ∀ (Φ : SmoothCcTensor g 4 2) (W : SmoothCcTensor g 4 4)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 4 2 y
        (Φ.toSection y) ≤ A ^ 2) →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 4 4 y
        (W.toSection y) ≤ B ^ 2) →
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j
          (ccOperatorFieldComp (I := I) (M := M) g 4 4 2 Φ W)‖ ^ 2) ≤
        Cr * (B ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j Φ‖ ^ 2) +
          A ^ 2 * (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 4 j W‖ ^ 2))) :
    let Kr := Cr * (Dp ^ 2 * Kt + Tp * (4 * Dj ^ 2))
    (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kr * N ^ 2 := by
  let Kr : ℝ := Cr * (Dp ^ 2 * Kt + Tp * (4 * Dj ^ 2))
  unfold RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
  refine (happR
    (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)
    (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)
    (Real.sqrt Tp * x) Dp
    (mul_nonneg (Real.sqrt_nonneg _) hx) hDp
    (fun y => by simpa only [mul_pow, Real.sq_sqrt hTp] using htransPt y)
    hdagPt).trans ?_
  calc
    Cr * (Dp ^ 2 * (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j
          (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)‖ ^ 2) +
      (Real.sqrt Tp * x) ^ 2 * (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 4 j
          (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)‖ ^ 2)) ≤
      Cr * (Dp ^ 2 * (Kt * N ^ 2) +
        (Tp * x ^ 2) * (Dj * (1 + N)) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hTp]
          exact mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_left htransJet (sq_nonneg Dp))
              (mul_le_mul_of_nonneg_left hdagJet
                (mul_nonneg hTp (sq_nonneg x)))) hCr
    _ ≤ Kr * N ^ 2 := by
      dsimp only [Kr]
      conv_rhs => rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hCr
      calc
        Dp ^ 2 * (Kt * N ^ 2) + (Tp * x ^ 2) * (Dj * (1 + N)) ^ 2 ≤
          (Dp ^ 2 * Kt) * N ^ 2 + (Tp * (4 * Dj ^ 2)) * N ^ 2 := by
            exact add_le_add (by ring_nf; exact le_rfl) (by
              calc
                _ = (Tp * Dj ^ 2) * (x ^ 2 * (1 + N) ^ 2) := by ring
                _ ≤ (Tp * Dj ^ 2) * (4 * N ^ 2) :=
                  mul_le_mul_of_nonneg_left hxPsq
                    (mul_nonneg hTp (sq_nonneg Dj))
                _ = (Tp * (4 * Dj ^ 2)) * N ^ 2 := by ring)
        _ = (Dp ^ 2 * Kt + Tp * (4 * Dj ^ 2)) * N ^ 2 := by ring

theorem ricciConnectionDifferenceTopOrderCoefficient_h3_of_metricWeight_and_principal
    (g : SmoothRiemannianMetric I M)
    (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (x N n4 Fq C2 Kw Qp Qj Cm Dp Dj Cr : ℝ)
    (hn4 : 0 ≤ n4) (hn4eq : (Module.finrank ℝ E : ℝ) ^ 4 = n4)
    (hFq : 0 ≤ Fq) (hC2 : 0 ≤ C2) (hQp : 0 ≤ Qp)
    (hCm : 0 ≤ Cm) (hDp : 0 ≤ Dp) (hCr : 0 ≤ Cr)
    (hx : 0 ≤ x) (hxN : x ≤ N)
    (hxPsq : x ^ 2 * (1 + N) ^ 2 ≤ 4 * N ^ 2)
    (hpairPt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 6 2 y
        ((cometricDoublePairTraceCoefficient g g).toSection y) ≤ Qp ^ 2)
    (hpairJet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 6 2 j
        (cometricDoublePairTraceCoefficient g g)‖ ^ 2) ≤ Qj ^ 2)
    (hWpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T).toSection y) ≤
          (Real.sqrt Fq * (C2 * x)) ^ 2)
    (hWjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kw * N ^ 2)
    (hdagPt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 4 y
        ((RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection y) ≤
          Dp ^ 2)
    (hdagJet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 4 j
        (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)‖ ^ 2) ≤
          (Dj * (1 + N)) ^ 2)
    (happM : ∀ (Φ : SmoothCcTensor g 6 2) (W : SmoothCcTensor g 4 6)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 6 2 y
        (Φ.toSection y) ≤ A ^ 2) →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 4 6 y
        (W.toSection y) ≤ B ^ 2) →
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j
          (ccOperatorFieldComp (I := I) (M := M) g 4 6 2 Φ W)‖ ^ 2) ≤
        Cm * (B ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 6 2 j Φ‖ ^ 2) +
          A ^ 2 * (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 6 j W‖ ^ 2)))
    (happR : ∀ (Φ : SmoothCcTensor g 4 2) (W : SmoothCcTensor g 4 4)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 4 2 y
        (Φ.toSection y) ≤ A ^ 2) →
      (∀ y : M, riemannianFiberNormSq (I := I) (M := M) g 4 4 y
        (W.toSection y) ≤ B ^ 2) →
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j
          (ccOperatorFieldComp (I := I) (M := M) g 4 4 2 Φ W)‖ ^ 2) ≤
        Cr * (B ^ 2 * (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j Φ‖ ^ 2) +
          A ^ 2 * (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 4 j W‖ ^ 2))) :
    let Wp := Fq * C2 ^ 2
    let Km := Cm * (n4 * Wp * Qj ^ 2 + Qp ^ 2 * (n4 * Kw))
    let Mp := Qp ^ 2 * (n4 * Wp)
    let Kt := 4 * Km
    let Tp := 4 * Mp
    let Kr := Cr * (Dp ^ 2 * Kt + Tp * (4 * Dj ^ 2))
    (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kr * N ^ 2 := by
  let Wp : ℝ := Fq * C2 ^ 2
  let Km : ℝ := Cm * (n4 * Wp * Qj ^ 2 + Qp ^ 2 * (n4 * Kw))
  let Mp : ℝ := Qp ^ 2 * (n4 * Wp)
  let Kt : ℝ := 4 * Km
  let Tp : ℝ := 4 * Mp
  let Kr : ℝ := Cr * (Dp ^ 2 * Kt + Tp * (4 * Dj ^ 2))
  have hTp : 0 ≤ Tp := by dsimp only [Tp, Mp, Wp]; positivity
  obtain ⟨htransPt, htransJet⟩ := ricciConnectionDifferenceDerivativeTransposedCoefficient_h3_of_metricWeight
    (I := I) (M := M) g gm T x N n4 Fq C2 Kw Qp Qj Cm
    hn4 hn4eq hFq hC2 hQp hCm hx hxN hpairPt hpairJet hWpt hWjet happM
  change (∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection y) ≤
          Tp * x ^ 2) at htransPt
  change (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kt * N ^ 2 at htransJet
  exact ricciConnectionDifferenceTopOrderCoefficient_h3_of_transposed_and_principal
    (I := I) (M := M) g gm T x N Dp Dj Kt Tp Cr
    hDp hTp hCr hx hxPsq htransPt htransJet hdagPt hdagJet happR

set_option backward.isDefEq.respectTransparency false in
theorem ricciConnectionDifferenceTopOrderCoefficient_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) delta)
            (hdeltaZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) delta),
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
          ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
          let gm := DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
            (I := I) g T 0 hdelta hdeltaZ a
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 2 j
              (RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
            (C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨rhoF, Cf, hrhoF, hCf, hfull⟩ :=
    fullRaised_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨rhoD, Dp, Dj, hrhoD, hDp, hDj, hdag⟩ :=
    ricciConnectionPrincipalCoefficient_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨rhoQ, Qp, Qj, hrhoQ, hQp, hQj, hpair⟩ :=
    cometricDoublePairTraceCoefficient_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Cw, hCw, happW⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 0 2 2
  obtain ⟨Cm, hCm, happM⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 4 6 2
  obtain ⟨Cr, hCr, happR⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 4 4 2
  obtain ⟨Cmor, hCmor, hmor⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hΛ 0 2
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  let C2 : ℝ := hs2FibreActionC Cmor Kcurv.rankTwo
  let C3 : ℝ := h3CovsumC Kcurv.rankTwo Kcurv.rankThree
  let n : ℝ := Module.finrank ℝ E
  let n4 : ℝ := n ^ 4
  let Fq : ℝ := n * (n ^ 2 * (1 / (1 - (1 / 3 : ℝ))) ^ 2)
  let Kw : ℝ := Cw * (4 * C2 ^ 2 * Cf ^ 2 + Fq * C3 ^ 2)
  let Wp : ℝ := Fq * C2 ^ 2
  let Km : ℝ := Cm * (n4 * Wp * Qj ^ 2 + Qp ^ 2 * (n4 * Kw))
  let Mp : ℝ := Qp ^ 2 * (n4 * Wp)
  let Kt : ℝ := 4 * Km
  let Tp : ℝ := 4 * Mp
  let Kr : ℝ := Cr * (Dp ^ 2 * Kt + Tp * (4 * Dj ^ 2))
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; exact hs2FibreAct_nonneg hCmor _
  have hC3 : 0 ≤ C3 := by dsimp only [C3]; exact h3CovsumC_nonneg _ _
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hn4 : 0 ≤ n4 := by dsimp only [n4]; positivity
  have hFq : 0 ≤ Fq := by dsimp only [Fq]; positivity
  have hKr : 0 ≤ Kr := by dsimp only [Kr]; positivity
  refine ⟨min (min (min rhoF rhoD) rhoQ) 1, Real.sqrt Kr,
    lt_min (lt_min (lt_min hrhoF hrhoD) hrhoQ) (by norm_num),
    Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet T delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let P : SmoothCcTensor g 0 2 := a • T
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  have hx : 0 ≤ x := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hx1 : x ≤ 1 := hT2.trans (min_le_right _ _)
  have hxN : x ≤ N := by
    dsimp only [x, N]
    exact ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have ha0 : 0 ≤ a := ha.1
  have hP2F : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rhoF := by
    rw [show P = a • T from rfl, ccTensorToHs_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_left hx ha.2).trans
      (hT2.trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _))))
  have hP2D : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rhoD := by
    rw [show P = a • T from rfl, ccTensorToHs_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_left hx ha.2).trans
      (hT2.trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _))))
  have hP3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖ ≤ N := by
    rw [show P = a • T from rfl, ccTensorToHs_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_of_le_one_left hN ha.2
  have hdeltaP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta := by
    have h := DifferentialGeometry.PDE.DeTurck.RicciLinearization.convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T 0 hdelta hdeltaZ ha.1 ha.2
    have hscalar : (1 - a) * delta + a * delta = delta := by ring
    rw [hscalar] at h
    simpa only [P, convexPerturbation, smul_zero, zero_add] using h
  have hmem : a ∈ DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPathDomain delta delta :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.Icc_subset_metricPerturbationPathDomain
      (lt_of_le_of_lt hdelta_le (by norm_num))
      (lt_of_le_of_lt hdelta_le (by norm_num)) ha
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa only [gm, P, convexPerturbation, smul_zero, zero_add] using
      DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hdelta hdeltaZ hmem y v w
  obtain ⟨hfullPt, hfullJet⟩ := hfull g hEq hjet P gm hP2F htie
  obtain ⟨hdagPt, hdagJet⟩ :=
    hdag g hEq hjet P gm hdelta_le hdelta0 hdeltaP hP2D htie
  have hzero2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ rhoQ := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hrhoQ.le
  have htie0 : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2) y v w := by
    intro y v w
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  obtain ⟨hpairPt, hpairJetRaw⟩ := hpair g hEq hjet
    (0 : SmoothCcTensor g 0 2) g hdelta_le hdelta0 hdeltaZ hzero2 htie0
  have hpairJet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 6 2 j
        (cometricDoublePairTraceCoefficient g g)‖ ^ 2) ≤ Qj ^ 2 := by
    have hz3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ = 0 := by
      rw [show (0 : SmoothCcTensor g 0 2) =
          (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
        ccTensorToHs_smul, zero_smul, norm_zero]
    simpa only [hz3, add_zero, mul_one] using hpairJetRaw
  obtain ⟨hact2, hact3⟩ := hKcurv.bounds g hEq hjet
  have hmor' : ∀ (S : SmoothCcTensor g 0 2) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y (S.toSection y) ≤
        Cmor ^ 2 * ∑ b ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 2 b S‖ ^ 2 := by
    intro S y
    rw [hDim]
    norm_num
    exact hmor g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) S y
  have hTpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y (T.toSection y) ≤
        (C2 * x) ^ 2 := by
    intro y
    simpa only [C2, x, mul_pow] using
      hs2_fiber_sq_action (I := I) (M := M) hDim g hact2 hmor' T y
  have hTjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ (C3 * N) ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
      _ ≤ (C3 * N) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg _)
        (by simpa only [C3, N] using
          covsum_hs_three (I := I) (M := M) g 2 hact2 hact3 T) 2
  have hxP : x * (1 + N) ≤ 2 * N := by
    have hxn : x * N ≤ N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1 hN
    nlinarith
  have hxPsq : x ^ 2 * (1 + N) ^ 2 ≤ 4 * N ^ 2 := by
    have hs := pow_le_pow_left₀ (mul_nonneg hx (by positivity)) hxP 2
    calc
      x ^ 2 * (1 + N) ^ 2 = (x * (1 + N)) ^ 2 := by ring
      _ ≤ (2 * N) ^ 2 := hs
      _ = 4 * N ^ 2 := by ring
  let F : SmoothCcTensor g 2 2 :=
    slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)
  have hFpt : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 y (F.toSection y) ≤ Fq := by
    intro y
    simpa only [F, Fq, n, pow_one] using
      full_slot_pointwise (I := I) (M := M) g gm P htie
        hdelta_le hdelta0 hdeltaP 1 y
  have hFjet : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 2 2 j F‖ ^ 2) ≤
        (Cf * (1 + N)) ^ 2 :=
    hfullJet.trans (pow_le_pow_left₀ (mul_nonneg hCf (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hCf) 2)
  obtain ⟨hWpt, hWjet⟩ := ricciConnectionDifferenceDerivativeMetricWeight_h3_of_metricComparison
    (I := I) (M := M) g gm T x N Fq C2 C3 Cf Cw
    hFq hC2 hCw hx hFpt hFjet hTpt hTjet hxPsq (happW g hEq)
  change (∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 y
        ((RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T).toSection y) ≤
          (Real.sqrt Fq * (C2 * x)) ^ 2) at hWpt
  change (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j
        (RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g gm T)‖ ^ 2) ≤
          Kw * N ^ 2 at hWjet
  have hdagJetN : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 4 j
        (RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm)‖ ^ 2) ≤
          (Dj * (1 + N)) ^ 2 :=
    hdagJet.trans (pow_le_pow_left₀ (mul_nonneg hDj (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP3) hDj) 2)
  have hr := ricciConnectionDifferenceTopOrderCoefficient_h3_of_metricWeight_and_principal
    (I := I) (M := M) g gm T x N n4 Fq C2 Kw Qp Qj Cm Dp Dj Cr
    hn4 rfl hFq hC2 hQp hCm hDp hCr hx hxN hxPsq
    hpairPt hpairJet hWpt hWjet hdagPt hdagJetN
    (happM g hEq) (happR g hEq)
  change (∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 4 2 j
      (RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
        (Real.sqrt Kr * N) ^ 2
  change (∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 4 2 j
      (RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
        Kr * N ^ 2 at hr
  exact hr.trans_eq (by rw [mul_pow, Real.sq_sqrt hKr])

theorem ricciDeTurckTopOrderCoefficient_h3_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ b : ℕ, b ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2)
          (_hT : ∀ (x : M) (u v : TangentSpace I x),
            ccTensorBilin (I := I) g T x u v =
              ccTensorBilin (I := I) g T x v u)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) delta)
            (hdeltaZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) delta),
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
          ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
          let gm := DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
            (I := I) g T 0 hdelta hdeltaZ a
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 4 2 j
              (lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                (-2 * a : ℝ) •
                  RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T)‖ ^ 2) ≤
            (C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨rhoL, CL, hrhoL, hCL, hlie⟩ :=
    lie_second_order_expansion_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨rhoP, CP, hrhoP, hCP, hphi⟩ :=
    principalDefect_path_h3_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨rhoR, CR, hrhoR, hCR, hricci⟩ :=
    ricciConnectionDifferenceTopOrderCoefficient_h3_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨min (min rhoL rhoP) rhoR, CL + CP + 2 * CR,
    lt_min (lt_min hrhoL hrhoP) hrhoR, by positivity, ?_⟩
  intro g hEq hjet T hT delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  let L : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a
  let P : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let R : SmoothCcTensor g 4 2 :=
    RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
  have hT2L : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rhoL :=
    hT2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hT2P : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rhoP :=
    hT2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT2R : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rhoR :=
    hT2.trans (min_le_right _ _)
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta_le (by norm_num)
  have hx : 0 ≤ ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ :=
    norm_nonneg _
  have hzero : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hx
  have hL : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j L‖ ^ 2) ≤ (CL * N) ^ 2 := by
    simpa only [L, N] using
      hlie g hEq hjet T hT hdelta_le hdelta0 hdelta hdeltaZ hT2L ha
  have hP : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j P‖ ^ 2) ≤ (CP * N) ^ 2 := by
    have hp := (hphi g hEq hjet T (0 : SmoothCcTensor g 0 2)
      hdelta_lt hdelta hdelta_lt hdeltaZ hx hT2P le_rfl hzero ha.1 ha.2).2
    have hzero3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ = 0 := by
      rw [show (0 : SmoothCcTensor g 0 2) =
          (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
        ccTensorToHs_smul, zero_smul, norm_zero]
    rw [hzero3, add_zero] at hp
    simpa only [P, gm, N] using hp
  have hR : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 4 2 j R‖ ^ 2) ≤ (CR * N) ^ 2 := by
    simpa only [R, gm, N] using
      hricci g hEq hjet T hdelta_le hdelta0 hdelta hdeltaZ hT2R ha
  have hN : 0 ≤ N := norm_nonneg _
  have hLP := covariantJetNormSq_add_le_sq g (by positivity : 0 ≤ CL * N)
    (by positivity : 0 ≤ CP * N) (m := 3) (S := L) (V := P) hL hP
  have hRs : covariantJetNormSq g 3 ((-2 * a : ℝ) • R) ≤ (2 * CR * N) ^ 2 := by
    rw [covariantJetNormSq_smul]
    refine (mul_le_mul (by nlinarith [ha.1, ha.2] : (-2 * a) ^ 2 ≤ (2 : ℝ) ^ 2)
      hR (covariantJetNormSq_nonneg g _) (sq_nonneg _)).trans_eq ?_
    ring
  refine (covariantJetNormSq_add_le_sq g (by positivity) (by positivity) hLP hRs).trans_eq ?_
  ring
end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
