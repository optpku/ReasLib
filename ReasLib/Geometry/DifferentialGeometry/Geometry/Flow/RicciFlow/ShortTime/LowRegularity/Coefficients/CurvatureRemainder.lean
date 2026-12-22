/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.ConnectionDifferenceEstimates
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.MetricPath
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder

/-!
# Curvature remainders in the Ricci–DeTurck linearization

In either of the first two jet orders, the increment of a quadratic term
contains one differentiated factor and one factor in the second jet.
Bounding both factors before tracing gives the same quartic weight for
both orders of the remainder.
-/

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Elliptic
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
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem affineIncrement_le {a b c A D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    (a * D + b * D + c * A * D) ^ 2 ≤ (a + b + c) ^ 2 * ((1 + A) ^ 2 * D ^ 2) := by
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith only [mul_nonneg (mul_nonneg (add_nonneg ha hb) hA) hD, mul_nonneg hc hD]

/-- Both factors of the quadratic curvature expression have the same
dependence on the next jet of the input difference. -/
theorem connectionDifference_curvatureFactors_increment
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ∃ C W : ℝ → ℝ, (∀ R, 0 ≤ R → 0 ≤ C R) ∧ (∀ R, 0 ≤ R → 0 ≤ W R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
        (_ : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
        (_ : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g U x u v = ccTensorBilin g U x v u)
        (_ : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v = g.inner x u v + ccTensorBilinSymm g T x u v)
        (_ : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v = g.inner x u v + ccTensorBilinSymm g U x u v)
        {δ : ℝ} (_ : δ ≤ 1 / 3) (_ : 0 ≤ δ)
        (_ : gFibreOpBound g (ccTensorBilinSymm g T) δ)
        (_ : gFibreOpBound g (ccTensorBilinSymm g U) δ)
        (_ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
        (R A D : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D →
        covariantJetNormSq g 2 T ≤ R ^ 2 → covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 → covariantJetNormSq g (m + 1) (T - U) ≤ D ^ 2 →
        covariantJetNormSq g m (bilinearSlotInsertionCoefficient g 2
            (connectionDifferenceEndomorphism g gT) -
          bilinearSlotInsertionCoefficient g 2 (connectionDifferenceEndomorphism g gU)) ≤
          C R * ((1 + A) ^ 2 * D ^ 2) ∧
        covariantJetNormSq g m (connectionDifferenceMetricLoweredTensor g gT -
          connectionDifferenceMetricLoweredTensor g gU) ≤ W R * ((1 + A) ^ 2 * D ^ 2) := by
  let d := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  rcases hm with rfl | rfl
  · obtain ⟨B₀, B₁, hB₀, hB₁, hB⟩ := connectionDifferenceInsertion_pair_h1 hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
    obtain ⟨W₀, W₁, hW₀, hW₁, hW⟩ := connectionDifferenceMetricLoweredTensor_pair_h1 hDim g
    refine ⟨fun R => (d * B₀ R + d * B₁ R) ^ 2, fun R => (W₀ R + W₁ R) ^ 2,
      fun _ _ => sq_nonneg _, fun _ _ => sq_nonneg _, ?_⟩
    intro gT gU T U hT hU ht hu δ hδ h0 hδT hδU hδZ R A D hR hA hD hT2 hU2 hT3 hTU
    constructor
    · refine (hB gT gU T U hT hU ht hu hδ h0 hδT hδ h0 hδU R A D hR hA hD hU2 hT3 hTU).trans ?_
      simpa only [d, zero_mul, add_zero] using affineIncrement_le
        (mul_nonneg hd (hB₀ R hR)) le_rfl (mul_nonneg hd (hB₁ R hR)) hA hD
    · refine (hW gT gU T U hT hU ht hu hδ h0 hδT hδU hδZ R A D hR hA hD hT2 hU2 hT3 hTU).trans ?_
      simpa only [zero_mul, add_zero] using affineIncrement_le (hW₀ R hR) le_rfl (hW₁ R hR) hA hD
  · obtain ⟨B₀, B₁, hB₀, hB₁, hB⟩ :=
      exists_bilinearSlotInsertionCoefficient_connectionDifferenceEndomorphism_jet_two_difference_bound
        hDim g
    obtain ⟨W₀, W₁, hW₀, hW₁, hW⟩ := connectionDifferenceMetricLoweredTensor_pair_h2 hDim g
    refine ⟨fun R => (d * B₀ R + d * B₁ R + d * B₁ R) ^ 2,
      fun R => (W₀ R + W₁ R + W₁ R) ^ 2, fun _ _ => sq_nonneg _, fun _ _ => sq_nonneg _, ?_⟩
    intro gT gU T U hT hU ht hu δ hδ h0 hδT hδU hδZ R A D hR hA hD hT2 hU2 hT3 hTU
    have h2 := (covariantJetNormSq_mono g (by decide : 2 ≤ 3) (T - U)).trans hTU
    constructor
    · refine (hB gT gU T U hT hU ht hu hδ h0 hδT hδU R A D D hR hA hD hD
        hU2 hT3 h2 hTU).trans ?_
      exact affineIncrement_le (mul_nonneg hd (hB₀ R hR)) (mul_nonneg hd (hB₁ R hR))
        (mul_nonneg hd (hB₁ R hR)) hA hD
    · refine (hW gT gU T U hT hU ht hu hδ h0 hδT hδU hδZ R A D D hR hA hD hD
        hT2 hU2 hT3 h2 hTU).trans ?_
      exact affineIncrement_le (hW₀ R hR) (hW₁ R hR) (hW₁ R hR) hA hD

/-- The untraced remainder vanishes at zero and grows at most quadratically
in the third jet. This estimate is independent of the path parameter. -/
theorem curvatureRemainder_growth
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    MetricPathCoefficient.HasJetGrowthBound (deTurckLieCovariantDerivativeRemainderTensor g) 2
      (fun A => (A + A ^ 2) ^ 2) := by
  obtain ⟨Cc, hCc, hc⟩ := exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound hDim g
  obtain ⟨Cq, hCq, hq⟩ := exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_bound
    hDim g
  obtain ⟨B, _, hb⟩ := connectionDifferenceInsertion_h2_bound hDim g
  obtain ⟨W, _, hw⟩ := exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_bound hDim g
  let d := (Module.finrank ℝ E : ℝ)
  refine ⟨fun R => 2 * (Cc + Cq * ((d * B R) ^ 2 * W R ^ 2)), fun _ _ => by positivity, ?_⟩
  intro T hT δ hδ h0 hδT hδZ R A hR hA hT2 hT3 s hs
  obtain ⟨ht, hTie, hp⟩ := MetricPathCoefficient.radial_geometry
    g T hT (lt_of_le_of_lt hδ (by norm_num)) hδT hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hP3 := MetricPathCoefficient.radial_jet_le hs hT3
  have hB := hb _ _ ht hTie hδ h0 hp hδZ R A hR hA hP2 hP3
  have hW := hw _ _ ht hTie hδ h0 hp hδZ R A hR hA hP2 hP3
  have hx := radial_curvature_jet_le hs hCc hc
    ((covariantJetNormSq_mono g (by decide : 2 ≤ 3) T).trans hT3)
  have hy := (hq (metricPerturbationPath g T 0 hδT hδZ s)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hB hW (covariantJetNormSq_nonneg g _) (sq_nonneg _)) hCq)
  rw [deTurckLieCovariantDerivativeRemainderTensor_eq]
  refine (covariantJetNormSq_sub_le g 2 _ _).trans ?_
  rw [mul_assoc 2, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (hx.trans ?_) (hy.trans ?_)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hA (le_add_of_nonneg_right (sq_nonneg _)) 2) hCc
  · calc
      _ = Cq * ((d * B R) ^ 2 * W R ^ 2) * (A ^ 2) ^ 2 := by unfold d; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left hA) 2) (by positivity)

/-- At orders one and two, the increment uses one additional derivative
of the input difference and the same quartic weight. -/
theorem curvatureRemainder_increment
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    {m : ℕ} (hm : m = 1 ∨ m = 2) :
    MetricPathCoefficient.HasJetIncrementBound (deTurckLieCovariantDerivativeRemainderTensor g) m
      (fun A => (1 + A) ^ 4) := by
  obtain ⟨Cc, hCc, hc⟩ := exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound hDim g
  obtain ⟨Cq, hCq, hq⟩ :=
    exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_difference_bound hDim g m hm
  obtain ⟨B, _, hb⟩ := connectionDifferenceInsertion_h2_bound hDim g
  obtain ⟨W, _, hw⟩ := exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_bound hDim g
  obtain ⟨J, L, hJ, hL, hpair⟩ := connectionDifference_curvatureFactors_increment hDim g hm
  let d := (Module.finrank ℝ E : ℝ)
  let K := fun R => (d * B R) ^ 2 * L R + J R * W R ^ 2
  have hK : ∀ R, 0 ≤ R → 0 ≤ K R := fun R hR =>
    add_nonneg (mul_nonneg (sq_nonneg _) (hL R hR)) (mul_nonneg (hJ R hR) (sq_nonneg _))
  refine ⟨fun R => 2 * (Cc + Cq * K R),
    fun R hR => mul_nonneg (by norm_num) (add_nonneg hCc (mul_nonneg hCq (hK R hR))), ?_⟩
  intro T U hT hU δ hδ h0 hδT hδU hδZ R A D hR hA hD hT2 hU2 hT3 hU3 hTU s hs
  have hlt := lt_of_le_of_lt hδ (by norm_num : (1 : ℝ) / 3 < 1)
  obtain ⟨ht, htie, hp⟩ := MetricPathCoefficient.radial_geometry g T hT hlt hδT hδZ hs
  obtain ⟨hu, huie, hq'⟩ := MetricPathCoefficient.radial_geometry g U hU hlt hδU hδZ hs
  have hP2 := MetricPathCoefficient.radial_jet_le hs hT2
  have hQ2 := MetricPathCoefficient.radial_jet_le hs hU2
  have hP3 := MetricPathCoefficient.radial_jet_le hs hT3
  have hQ3 := MetricPathCoefficient.radial_jet_le hs hU3
  have hB := hb _ _ hu huie hδ h0 hq' hδZ R A hR hA hQ2 hQ3
  have hW := hw _ _ ht htie hδ h0 hp hδZ R A hR hA hP2 hP3
  obtain ⟨hΔB, hΔW⟩ := hpair _ _ _ _ ht hu htie huie hδ h0 hp hq' hδZ
    R A D hR hA hD hP2 hQ2 hP3 (MetricPathCoefficient.radial_sub_jet_le hs hTU)
  have hx := radial_curvature_jet_le hs hCc hc
    ((covariantJetNormSq_mono g (by omega : 2 ≤ m + 1) (T - U)).trans hTU)
  have hy := (hq (metricPerturbationPath g T 0 hδT hδZ s)
      (metricPerturbationPath g U 0 hδU hδZ s)).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hB hΔW (covariantJetNormSq_nonneg g _) (sq_nonneg _))
      (mul_le_mul hΔB hW (covariantJetNormSq_nonneg g _)
        (mul_nonneg (hJ R hR) (by positivity)))) hCq)
  rw [deTurckLieCovariantDerivativeRemainderTensor_eq, deTurckLieCovariantDerivativeRemainderTensor_eq,
    sub_sub_sub_comm, ← smul_sub, riemannCurvatureCoefficientField_sub]
  refine (covariantJetNormSq_sub_le g m _ _).trans ?_
  rw [mul_assoc 2, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hy.trans ?_)) (by norm_num)
  · refine (covariantJetNormSq_mono g (by omega : m ≤ 2) _).trans (hx.trans ?_)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right hA))) hCc
  · calc
      _ = Cq * K R * (A ^ 2 * (1 + A) ^ 2 * D ^ 2) := by unfold K d; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          (mul_nonneg hCq (hK R hR))
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hA (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)).trans_eq
          (by ring)

/-- The part of the covariant derivative contribution left after removing the principal pairing. -/
abbrev RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath (g : SmoothRiemannianMetric I M) :
    MetricPathCoefficient g 2 2 :=
  fun T {_} hδT hδZ s =>
    deTurckLieCovariantDerivativeTermField g (metricPerturbationPath g T 0 hδT hδZ s) g -
      deTurckLieTopOrderPairingFamily g T hδT hδZ lieDecompositionQ lieDecompositionEps s

omit [SigmaCompactSpace M] in
/-- Removing the principal pairing leaves the metric trace of the
remainder, with two extra slots arranged in the trace order. -/
theorem RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
    {δ : ℝ} (hδ : δ < 1)
    (hδT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
    (hδZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath g T hδT hδZ s =
      (-1 : ℝ) • ccOperatorFieldComp g 2 6 2
        (cometricDoublePairTraceCoefficient g (metricPerturbationPath g T 0 hδT hδZ s))
        (permutedSlotExtension g 0 4 2 pairTracePermutation
          (deTurckLieCovariantDerivativeRemainderTensor g T hδT hδZ s)) :=
  lrTerm_sub_family_eq_pairTrace g T hδ hδT hδZ hT hs

/-- The same contraction bound applies to the first and second jet of
the covariant derivative remainder. -/
theorem RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath_bound
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    {m : ℕ} {weight : ℝ → ℝ} (hm : m = 1 ∨ m = 2)
    (hw : ∀ A, 0 ≤ A → (1 + A) ^ 4 ≤ weight A) :
    (RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath g).HasJetDifferenceBound m
      (fun b A D N => b * (weight A * (D ^ 2 + N ^ 2))) := by
  obtain ⟨K, hK, hcomp, _⟩ :=
    exists_mixed_operatorFieldComposition_jet_bound hDim g 2 6 2 hm
  have hnonneg : ∀ A : ℝ, 0 ≤ A → 0 ≤ weight A := fun A hA => le_trans (by positivity : 0 ≤ (1 + A) ^ 4) (hw A hA)
  refine MetricPathCoefficient.HasJetIncrementBound.contract (k := 2)
    (deTurckLieCovariantDerivativeRemainderTensor g) ?_ ?_ hnonneg
    (cometricDoublePairTraceCoefficient g) (pairTrace_h2_bounds hDim g)
    ⟨K, hK, hcomp⟩ pairTracePermutation (-1) _
    (RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath_eq g)
  · obtain ⟨C, hC, h⟩ := curvatureRemainder_growth hDim g
    refine ⟨C, hC, ?_⟩
    intro T ht δ hδ h0 hT hZ R A hR hA hT2 hT3 s hs
    refine (covariantJetNormSq_mono g (by omega : m ≤ 2) _).trans
      ((h T ht hδ h0 hT hZ R A hR hA hT2 hT3 hs).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (hC R hR)
    refine le_trans ?_ (hw A hA)
    have he : A + A ^ 2 ≤ (1 + A) ^ 2 := by nlinarith
    exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by ring)
  · obtain ⟨C, hC, h⟩ := curvatureRemainder_increment hDim g hm
    refine ⟨C, hC, ?_⟩
    intro T U ht hu δ hδ h0 hT hU hZ R A D hR hA hD hT2 hU2 hT3 hU3 hTU s hs
    exact (h T U ht hu hδ h0 hT hU hZ R A D hR hA hD hT2 hU2 hT3 hU3 hTU hs).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw A hA) (sq_nonneg _)) (hC R hR))

theorem RicciDeTurckLowOrder.covariantDerivativeRemainder_sq_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath g).HasSquaredDifferenceBound := by
  exact RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath_bound
    (weight := fun A => (1 + A) ^ 2 * (1 + A) ^ 2) hDim g (Or.inr rfl)
    (fun A _ => le_of_eq (by ring))

theorem RicciDeTurckLowOrder.exists_deTurckLieCovariantDerivative_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath g).HasThirdOrderDifferenceBound :=
  (RicciDeTurckLowOrder.covariantDerivativeRemainder_sq_bound hDim g).thirdOrder

theorem exists_deTurckLieCovariantDerivativeRemainder_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (RicciDeTurckLowOrder.covariantDerivativeRemainderAlongPath g).HasTameDifferenceBound :=
  (RicciDeTurckLowOrder.covariantDerivativeRemainder_sq_bound hDim g).tame

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
