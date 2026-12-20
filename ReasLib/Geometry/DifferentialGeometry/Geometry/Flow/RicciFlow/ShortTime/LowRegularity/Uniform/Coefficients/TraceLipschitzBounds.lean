/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CurvatureMonomialJetBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.InverseLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.CurvatureBounds
open DifferentialGeometry.Analysis.Spectral (cometricDoublePairTraceCoefficient pureTrace
  pureTrace_eq_trace_fullRaised covariantJetNormSq_pureTrace_self covariantJetNormSq_trace_comp_le)

/-! # Uniform trace and curvature bounds on H² balls

A single inverse metric estimate provides a radius independent of the
number of slots. The estimates for a pair of traces and for a curvature
monomial then follow by composition.
-/
set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev
  (MetricCoefficientJetBounds covariantJetNormSq covariantJetNormSq_operatorFieldComposition_sub_le_sq
   covariantJetNormSq_slotInsertEndoCc_metricComparison_sub_le permutedSlotExtension permutedSlotExtension_sub
   covariantJetNormSq_permutedSlotExtension_le)
open DifferentialGeometry.Analysis.Spectral (operatorFieldComposition_sub_right ccTensorToHs ccTensorToHs_zero pureTrace)
open DifferentialGeometry.Geometry.Connection
  (curvatureDecompositionMonomialCoeffField slotInsertEndoCc slotInsertEndoCc_sub)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The size and Lipschitz constants depend on the rank, the radius does not. -/
theorem pureTrace_h2_bounds_uniform
    (hDim : Module.finrank ℝ E = 3) (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : ℕ, ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 → MetricCovDerivOrderBoundOn Set.univ a g gBase Λ) →
        MetricCoefficientJetBounds g 2 2 (fun t _ => pureTrace g t p) ρ C B := by
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ := invCoeff_h2_lip_uniform hDim gBase hΛ
  refine ⟨ρ, hρ, ?_⟩
  intro p
  let vol := volCompareC (E := E) Λ * ((riemannianVolumeMeasure I M gBase) Set.univ).toReal
  have hvol : 0 ≤ vol := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  let A := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (p + 1) * vol)
  let D := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ p)
  let C := Real.sqrt (Module.finrank ℝ E : ℝ) * (D * Cinv)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, C * ρ + A, hC, by positivity, ?_⟩
  intro g hEq hjet
  have hbase : covariantJetNormSq g 2 (pureTrace g g p) ≤ A ^ 2 := by
    rw [show A ^ 2 = _ from Real.sq_sqrt (by positivity)]
    refine (covariantJetNormSq_pureTrace_self g p 2).le.trans ?_
    exact mul_le_mul_of_nonneg_left (volumeReal_cross gBase g hEq).1 (by positivity)
  refine MetricCoefficientJetBounds.of_sub_le hρ.le hC hA hbase ?_
  intro T U gT gU ht hu hT hU
  let N := ‖ccTensorToHs g 2 2 (T - U)‖
  have hslot := covariantJetNormSq_slotInsertEndoCc_metricComparison_sub_le g gT gU p 2
    (X := Cinv * N) (hinv g hEq hjet T U gT gU ht hu hT hU).2
  rw [pureTrace_eq_trace_fullRaised g gT p,
    pureTrace_eq_trace_fullRaised g gU p, ← operatorFieldComposition_sub_right]
  refine (covariantJetNormSq_trace_comp_le g (p := p) _ 2).trans ?_
  refine (mul_le_mul_of_nonneg_left hslot (Nat.cast_nonneg _)).trans_eq ?_
  unfold C N D
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Both trace factors are controlled on the same ball. -/
theorem pairTrace_h2_bounds_uniform
    (hDim : Module.finrank ℝ E = 3) (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 → MetricCovDerivOrderBoundOn Set.univ a g gBase Λ) →
        MetricCoefficientJetBounds g 2 2 (fun t _ => cometricDoublePairTraceCoefficient g t) ρ C B := by
  obtain ⟨ρ, hρ, htrace⟩ := pureTrace_h2_bounds_uniform hDim gBase hΛ
  obtain ⟨C₂, B₂, hC₂, hB₂, h₂⟩ := htrace 2
  obtain ⟨C₄, B₄, hC₄, hB₄, h₄⟩ := htrace 4
  obtain ⟨K, hK, hcomp⟩ := operatorFieldComposition_h2_h2_to_h2_uniform_bound hDim gBase hΛ 6 4 2
  refine ⟨ρ, K * (C₂ * B₄ + B₂ * C₄), K * B₂ * B₄, hρ, by positivity, by positivity, ?_⟩
  intro g hEq hjet
  exact (h₂ g hEq hjet).comp (h₄ g hEq hjet) hC₂ hB₂ hC₄ hB₄ hK
    (hcomp g hEq (hjet 1 (by decide)) (hjet 2 (by decide)))

theorem curvMono_h2_lip_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn Set.univ a g gBase Λ) →
        ∀ (T U : SmoothCcTensor g 0 2)
          (gT gU : SmoothRiemannianMetric I M),
          (∀ (y : M) (v w : TangentSpace I y),
            gT.inner y v w =
              g.inner y v w + ccTensorBilinSymm g T y v w) →
          (∀ (y : M) (v w : TangentSpace I y),
            gU.inner y v w =
              g.inner y v w + ccTensorBilinSymm g U y v w) →
          ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
          ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
          ∀ (S R : SmoothCcTensor g 0 2)
            (σ : Equiv.Perm (Fin 4)) (A D : ℝ),
            0 ≤ A → 0 ≤ D →
            covariantJetNormSq g 2 S ≤ A ^ 2 →
            covariantJetNormSq g 2 (S - R) ≤ D ^ 2 →
            covariantJetNormSq g 2
              (curvatureDecompositionMonomialCoeffField g gT
                  (ccTensorUnitValueSection g S) (ccTensorUnitValueSection_contMDiff g S) σ -
                curvatureDecompositionMonomialCoeffField g gU
                  (ccTensorUnitValueSection g R) (ccTensorUnitValueSection_contMDiff g R) σ) ≤
              (C * (A * ‖ccTensorToHs g 2 2 (T - U)‖ + D)) ^ 2 := by
  obtain ⟨ρ, Cp, Bp, hρ, hCp, hBp, hpair⟩ := pairTrace_h2_bounds_uniform hDim gBase hΛ
  obtain ⟨K, hK, hcomp⟩ := operatorFieldComposition_h2_h2_to_h2_uniform_bound hDim gBase hΛ 4 6 2
  refine ⟨ρ, 9 * K * max Cp Bp, hρ, by positivity, ?_⟩
  intro g hEq hjet T U gT gU ht hu hT hU S R σ A D hA hD hS hSR
  let N := ‖ccTensorToHs g 2 2 (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  let τ := curvatureActionMonomialPairTracePermutation σ
  let X := permutedSlotExtension g 0 2 4 τ
  have hx (V : SmoothCcTensor g 0 2) (Y : ℝ) (hV : covariantJetNormSq g 2 V ≤ Y ^ 2) :
      covariantJetNormSq g 2 (X V) ≤ (9 * Y) ^ 2 := by
    refine (covariantJetNormSq_permutedSlotExtension_le g 0 2 4 2 τ V).trans
      ((mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq ?_)
    rw [hDim]
    norm_num
    ring
  have hdx : covariantJetNormSq g 2 (X S - X R) ≤ (9 * D) ^ 2 := by
    rw [show X S - X R = X (S - R) from (permutedSlotExtension_sub g 0 2 4 τ S R).symm]
    exact hx _ _ hSR
  have hp := hpair g hEq hjet
  dsimp only [curvatureDecompositionMonomialCoeffField]
  rw [curvatureActionMonomialCoeffField_eq_pairTrace g gT S σ,
    curvatureActionMonomialCoeffField_eq_pairTrace g gU R σ]
  have hd := covariantJetNormSq_operatorFieldComposition_sub_le_sq hK
    (m := 2) (n := 2) (k := 2) (hcomp g hEq (hjet 1 (by decide)) (hjet 2 (by decide)))
    (cometricDoublePairTraceCoefficient g gT) (cometricDoublePairTraceCoefficient g gU)
    (X S) (X R) (Cp * N) Bp (9 * A) (9 * D)
    (by positivity) hBp (by positivity) (by positivity)
    (hp.sub_le T U gT gU ht hu hT hU) (hp.le U gU hu hU) (hx S A hS) hdx
  refine hd.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  calc
    _ ≤ K * (max Cp Bp * N * (9 * A) + max Cp Bp * (9 * D)) := by
      gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
    _ = 9 * K * max Cp Bp * (A * N + D) := by ring

theorem curv_pair_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn Set.univ a g gBase Λ) →
        ∀ (S R : SmoothCcTensor g 0 2)
          (σ : Equiv.Perm (Fin 4)) (D : ℝ),
          0 ≤ D →
          covariantJetNormSq g 2 (S - R) ≤ D ^ 2 →
          covariantJetNormSq g 2
            (curvatureDecompositionMonomialCoeffField g g
                (ccTensorUnitValueSection g S) (ccTensorUnitValueSection_contMDiff g S) σ -
              curvatureDecompositionMonomialCoeffField g g
                (ccTensorUnitValueSection g R) (ccTensorUnitValueSection_contMDiff g R) σ) ≤
            (C * D) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hlip⟩ := curvMono_h2_lip_uniform hDim gBase hΛ
  refine ⟨C, hC, ?_⟩
  intro g hEq hjet S R σ D hD hSR
  let A := Real.sqrt (covariantJetNormSq g 2 S)
  have hS : covariantJetNormSq g 2 S ≤ A ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm.le
  have hzero : ‖ccTensorToHs g 2 2 (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [ccTensorToHs_zero, norm_zero]
    exact hρ.le
  have hraw := hlip g hEq hjet 0 0 g g
    (by intro y v w; rw [ccTensorBilinSymm_zero_apply, add_zero])
    (by intro y v w; rw [ccTensorBilinSymm_zero_apply, add_zero])
    hzero hzero S R σ A D (Real.sqrt_nonneg _) hD hS hSR
  simpa only [sub_self, ccTensorToHs_zero, norm_zero, mul_zero, zero_add] using hraw

/-- For one background metric the same ball works simultaneously for every rank. -/
theorem pureTrace_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : ℕ, ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ => pureTrace g t p) ρ C B := by
  obtain ⟨Λ, hΛ, hj⟩ := metricCovDerivNorm_bddOn_le isCompact_univ 3 g g
  obtain ⟨ρ, hρ, htrace⟩ := pureTrace_h2_bounds_uniform hDim g hΛ
  refine ⟨ρ, hρ, ?_⟩
  intro p
  obtain ⟨C, B, hC, hB, hp⟩ := htrace p
  exact ⟨C, B, hC, hB, hp g (.refl _ g hΛ) hj⟩

/-- The same closed ball controls the size and increments of the four-slot
trace. The sum of the four absolute weights is two. -/
theorem ricciFourTrace_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ => ricciCometricFourTraceCastG0 g t) ρ C B := by
  obtain ⟨ρ, hρ, h⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨C, B, hC, hB, hf⟩ := h 2
  refine ⟨ρ, 2 * C, 2 * B, hρ, by positivity, by positivity, ?_⟩
  refine hf.map (ricciFourTraceCombination g) (ricciFourTraceCombination_sub g) ?_
  intro F
  norm_num
  exact covariantJetNormSq_ricciFourTraceCombination_le g 2 F

theorem pairTrace_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ => cometricDoublePairTraceCoefficient g t) ρ C B := by
  obtain ⟨Λ, hΛ, hj⟩ := metricCovDerivNorm_bddOn_le isCompact_univ 3 g g
  obtain ⟨ρ, C, B, hρ, hC, hB, h⟩ := pairTrace_h2_bounds_uniform hDim g hΛ
  exact ⟨ρ, C, B, hρ, hC, hB, h g (.refl _ g hΛ) hj⟩

theorem curv_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S R : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4))
        (D : ℝ), 0 ≤ D →
        covariantJetNormSq g 2 (S - R) ≤ D ^ 2 →
        covariantJetNormSq g 2
            (curvatureDecompositionMonomialCoeffField
                g g
                (ccTensorUnitValueSection g S)
                (ccTensorUnitValueSection_contMDiff
                  g S) σ -
              curvatureDecompositionMonomialCoeffField
                g g
                (ccTensorUnitValueSection g R)
                (ccTensorUnitValueSection_contMDiff
                  g R) σ) ≤
          (C * D) ^ 2 := by
  obtain ⟨Λ, hΛ, hj⟩ := metricCovDerivNorm_bddOn_le isCompact_univ 3 g g
  obtain ⟨C, hC, h⟩ := curv_pair_h2_uniform hDim g hΛ
  exact ⟨C, hC, h g (.refl _ g hΛ) hj⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
