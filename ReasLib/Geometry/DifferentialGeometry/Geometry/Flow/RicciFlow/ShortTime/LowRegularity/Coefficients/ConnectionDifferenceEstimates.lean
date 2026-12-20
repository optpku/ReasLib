/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.FirstOrderLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.InteriorProductJetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.ReindexedPureTraceCovariantJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.SlotIdentities
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.QuadraticJets

/-!
# Sobolev estimates for the connection difference

The same metric comparison controls the connection, its lowering, and
insertion into each tensor slot. The dimension factor for insertion is
independent of the order of the jet.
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

private local instance (x : M) :
    ContinuousAdd (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCorrection_sub_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ g_bg : SmoothRiemannianMetric I M)
        (P Q : SmoothCcTensor g 0 2),
        covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g g₁ g_bg P -
              metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g g₁ g_bg Q) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 (P - Q) *
            covariantJetNormSq (I := I) (M := M) g 2
              (metricLoweredConnectionDifference (I := I) (M := M) g g₁ g_bg) := by
  obtain ⟨C, hC, hmul⟩ :=
    metricLoweredConnectionDifferenceCorrection_sobolev_two_mul_bound (I := I) (M := M) hDim g
  refine ⟨C, hC, ?_⟩
  intro g₁ g_bg P Q
  rw [← metricLoweredConnectionDifferenceCorrection_sub (I := I) (M := M) g g₁ g_bg P Q]
  simpa only [covariantJetNormSq, Nat.reduceAdd] using hmul g₁ g_bg (P - Q)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem metricCorrection_tel
    (g gT gU g_bg : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) :
    metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg T -
        metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g_bg U =
      metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg (T - U) +
        (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg U -
          metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g_bg U) := by
  rw [metricLoweredConnectionDifferenceCorrection_sub (I := I) (M := M) g gT g_bg T U]
  abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricLoweredConnectionDifference_sub
    (g gT gU g_bg : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
      metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
        metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
  simp only [metricLoweredConnectionDifference_eq_sub]
  abel

theorem exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (lieCorrectionZeroRiemann (I := I) (M := M) g gT -
              lieCorrectionZeroRiemann (I := I) (M := M) g gU) ≤
          (C * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ, hρ, traceBounds⟩ := pureTrace_h2_bounds hDim g
  obtain ⟨Ct, _, hCt, _, htrace, _⟩ := traceBounds 2
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 2 4 2
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (lieCorrectionZeroRiemannLift (I := I) g)
  let Pn : ℝ := Real.sqrt JP
  let C : ℝ := Ca * Ct * Pn
  have hJP : 0 ≤ JP :=
    covariantJetNormSq_nonneg (I := I) (M := M) g
      (lieCorrectionZeroRiemannLift (I := I) g)
  have hPn : 0 ≤ Pn := Real.sqrt_nonneg _
  have hPnsq : Pn ^ 2 = JP := by
    simpa only [Pn] using Real.sq_sqrt hJP
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg hCa hCt) hPn
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let L : SmoothCcTensor g 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g gT -
      reindexedCometricDoubleTrace (I := I) (M := M) g gU
  have hN : 0 ≤ N := norm_nonneg _
  have hL :
      covariantJetNormSq (I := I) (M := M) g 2 L ≤ (Ct * N) ^ 2 := by
    rw [show L =
      pureTrace g gT 2 -
        pureTrace g gU 2 by
          simp only [L, reindexedCometricDoubleTrace_eq_pureTrace]]
    simpa only [N] using
      htrace T U gT gU hTtie hUtie hTHs hUHs
  have hApp :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 L
            (lieCorrectionZeroRiemannLift (I := I) g)) ≤
        (Ca * (Ct * N) * Pn) ^ 2 := by
    simpa only [covariantJetNormSq, JP] using
      happ L (lieCorrectionZeroRiemannLift (I := I) g) (Ct * N) Pn
        (mul_nonneg hCt hN) hPn hL
        (by
          simpa only [covariantJetNormSq, JP] using
            (le_of_eq hPnsq.symm))
  have heq :
      lieCorrectionZeroRiemann (I := I) (M := M) g gT -
          lieCorrectionZeroRiemann (I := I) (M := M) g gU =
        -ccOperatorFieldComp (I := I) (M := M) g 2 4 2 L
          (lieCorrectionZeroRiemannLift (I := I) g) := by
    rw [lieCorrectionZeroRiemann_eq_ccOperatorFieldComp, lieCorrectionZeroRiemann_eq_ccOperatorFieldComp]
    dsimp only [L]
    rw [operatorFieldComposition_sub_left]
    module
  rw [heq, covariantJetNormSq_neg]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 L
          (lieCorrectionZeroRiemannLift (I := I) g)) ≤
      (Ca * (Ct * N) * Pn) ^ 2 := hApp
    _ = (C * N) ^ 2 := by
      dsimp only [C]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_difference_covariantJetNormSq_le
    (g gT gU : SmoothRiemannianMetric I M) (m : ℕ) :
    covariantJetNormSq (I := I) (M := M) g m
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g m
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) := by
  exact covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (deTurckLieCovariantDerivativeSecondOrderCoefficient_sub_l2 g gT gU) m

theorem lieSecondOrder_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ 1 / 3) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ 1 / 3) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hconn⟩ :=
    connSec_sub_tame (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let fr : ℝ := Module.finrank ℝ E
  let B0 : ℝ → ℝ := fun R => fr * C0 R
  let B1 : ℝ → ℝ := fun R => fr * C1 R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨B0, B1, fun R hR => mul_nonneg hfr (hC0 R hR),
    fun R hR => mul_nonneg hfr (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let X : ℝ := C0 R * D3 + C1 R * D2 + C1 R * A * D2
  have hC :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) ≤ X ^ 2 := by
    simpa only [X] using
      hconn gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
      fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
        (connectionDifferenceSection (I := I) gT g -
          connectionDifferenceSection (I := I) gU g) := by
            simpa only [fr] using
              deTurckLieCovariantDerivativeSecondOrderCoefficient_difference_covariantJetNormSq_le g gT gU 2
    _ ≤ fr ^ 2 * X ^ 2 :=
      mul_le_mul_of_nonneg_left hC (sq_nonneg fr)
    _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
      simp only [B0, B1, X]
      ring

theorem lieSecondOrder_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ 1 / 3) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ 1 / 3) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hconn⟩ :=
    connSec_pair_h1 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let fr : ℝ := Module.finrank ℝ E
  let B0 : ℝ → ℝ := fun R => fr * C0 R
  let B1 : ℝ → ℝ := fun R => fr * C1 R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨B0, B1, fun R hR => mul_nonneg hfr (hC0 R hR),
    fun R hR => mul_nonneg hfr (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  let X : ℝ := C0 R * D2 + C1 R * A * D2
  have hC :
      covariantJetNormSq (I := I) (M := M) g 1
          (connectionDifferenceSection (I := I) gT g -
            connectionDifferenceSection (I := I) gU g) ≤ X ^ 2 := by
    simpa only [X] using
      hconn gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 hR hA hD2 hU2 hT3 hTU2
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
      fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 1
        (connectionDifferenceSection (I := I) gT g -
          connectionDifferenceSection (I := I) gU g) := by
            simpa only [fr] using
              deTurckLieCovariantDerivativeSecondOrderCoefficient_difference_covariantJetNormSq_le g gT gU 1
    _ ≤ fr ^ 2 * X ^ 2 :=
      mul_le_mul_of_nonneg_left hC (sq_nonneg fr)
    _ = (B0 R * D2 + B1 R * A * D2) ^ 2 := by
      simp only [B0, B1, X]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCorrection_pair
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU g_bg : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2),
        covariantJetNormSq (I := I) (M := M) g 2
            (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg T -
              metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g_bg U) ≤
          C *
            (covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
                covariantJetNormSq (I := I) (M := M) g 2
                  (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg) +
              covariantJetNormSq (I := I) (M := M) g 2 U *
                covariantJetNormSq (I := I) (M := M) g 2
                  (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
                    metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg)) := by
  obtain ⟨C₀, hC₀, hsub⟩ :=
    metricCorrection_sub_h2 (I := I) (M := M) hDim g
  obtain ⟨C₁, hC₁, hmove⟩ :=
    metricLoweredConnectionDifferenceCorrection_metric_difference_sobolev_two_bound (I := I) (M := M) hDim g
  let C : ℝ := 2 * max C₀ C₁
  have hCmax : 0 ≤ max C₀ C₁ := hC₀.trans (le_max_left C₀ C₁)
  refine ⟨C, mul_nonneg (by norm_num) hCmax, ?_⟩
  intro gT gU g_bg T U
  let X : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg (T - U)
  let Y : SmoothCcTensor g 0 3 :=
    metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg U -
      metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g_bg U
  let A : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 (T - U) *
      covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg)
  let B : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 U *
      covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
          metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg)
  have hA : 0 ≤ A := mul_nonneg
    (covariantJetNormSq_nonneg (I := I) (M := M) g (T - U))
    (covariantJetNormSq_nonneg (I := I) (M := M) g
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg))
  have hB : 0 ≤ B := mul_nonneg
    (covariantJetNormSq_nonneg (I := I) (M := M) g U)
    (covariantJetNormSq_nonneg (I := I) (M := M) g
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg))
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤ C₀ * A := by
    have hXraw := hsub gT g_bg T U
    rw [← metricLoweredConnectionDifferenceCorrection_sub (I := I) (M := M) g gT g_bg T U] at hXraw
    simpa only [X, A, mul_assoc] using hXraw
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤ C₁ * B := by
    have hYraw := hmove gT gU g_bg U
    change covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g_bg U -
          metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g_bg U) ≤
      C₁ * covariantJetNormSq (I := I) (M := M) g 2 U *
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
            metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg) at hYraw
    simpa only [Y, B, mul_assoc] using hYraw
  have hC₀max : C₀ * A ≤ max C₀ C₁ * A :=
    mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hA
  have hC₁max : C₁ * B ≤ max C₀ C₁ * B :=
    mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) hB
  rw [metricCorrection_tel (I := I) (M := M) g gT gU g_bg T U]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y
    _ ≤ 2 * (C₀ * A + C₁ * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ ≤ 2 * (max C₀ C₁ * A + max C₀ C₁ * B) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hC₀max hC₁max) (by norm_num)
    _ = C * (A + B) := by
      simp only [C]
      ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem metricLoweredConnectionDifference_self
    (g : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifference (I := I) (M := M) g g g = 0 := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  apply ContinuousMultilinearMap.ext
  intro m
  have hm : m = fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
    funext i
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hm, metricLoweredConnectionDifference_unitModel_apply]
  simp only [PDE.DeTurck.connectionDifference_self, Pi.zero_apply,
    zero_apply, map_zero]
  rfl

theorem metricCorrection_pair_h3
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
            metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 2 *
          (1 + covariantJetNormSq (I := I) (M := M) g 3 U) ^ 2 *
          covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
  obtain ⟨C, hC, hpair⟩ :=
    metricCorrection_pair (I := I) (M := M) hDim g
  obtain ⟨Kw, hKw, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let K : ℝ := 2 * C * Kw
  refine ⟨K, mul_nonneg (mul_nonneg (by norm_num) hC) hKw, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0
    hδT hδU hδZ
  let JT : ℝ := covariantJetNormSq (I := I) (M := M) g 3 T
  let JU : ℝ := covariantJetNormSq (I := I) (M := M) g 3 U
  let JD : ℝ := covariantJetNormSq (I := I) (M := M) g 3 (T - U)
  let WT : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g)
  let WD : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
      metricLoweredConnectionDifference (I := I) (M := M) g gU g)
  let A : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 (T - U) * WT
  let B : ℝ :=
    covariantJetNormSq (I := I) (M := M) g 2 U * WD
  let P : ℝ := (1 + JT) ^ 2 * (1 + JU) ^ 2
  have hZsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hZtie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have hJT : 0 ≤ JT := covariantJetNormSq_nonneg (I := I) (M := M) g T
  have hJU : 0 ≤ JU := covariantJetNormSq_nonneg (I := I) (M := M) g U
  have hJD : 0 ≤ JD := covariantJetNormSq_nonneg (I := I) (M := M) g (T - U)
  have hWT : 0 ≤ WT :=
    covariantJetNormSq_nonneg (I := I) (M := M) g
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g)
  have hWD : 0 ≤ WD :=
    covariantJetNormSq_nonneg (I := I) (M := M) g
      (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g)
  have hwTraw := hw gT g g T (0 : SmoothCcTensor g 0 2)
    hT hZsymm hTtie hZtie
    hδ_le hδ0 hδT hδ_le hδ0 hδZ
  have hwT : WT ≤ Kw * (1 + JT) * JT := by
    simpa only [WT, JT, metricLoweredConnectionDifference_self, sub_zero, covariantJetNormSq_zero,
      add_zero, one_mul, mul_one] using hwTraw
  have hwD : WD ≤ Kw * (1 + JT) * (1 + JU) * JD := by
    simpa only [WD, JT, JU, JD] using
      hw gT gU g T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
  have hD2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ JD := by
    simpa only [JD] using
      covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)
  have hU2 : covariantJetNormSq (I := I) (M := M) g 2 U ≤ JU := by
    simpa only [JU] using
      covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) U
  have hPA : (1 + JT) * JT ≤ P := by
    have hJT1 : JT ≤ 1 + JT := by linarith
    have h1JT : 0 ≤ 1 + JT := by linarith
    have h1U : 1 ≤ (1 + JU) ^ 2 := by nlinarith only [hJU]
    calc
      (1 + JT) * JT ≤ (1 + JT) * (1 + JT) :=
        mul_le_mul_of_nonneg_left hJT1 h1JT
      _ = ((1 + JT) * (1 + JT)) * 1 := by ring
      _ ≤ ((1 + JT) * (1 + JT)) * (1 + JU) ^ 2 :=
        mul_le_mul_of_nonneg_left h1U (mul_nonneg h1JT h1JT)
      _ = P := by simp only [P, pow_two]
  have hPB : (1 + JT) * (1 + JU) * JU ≤ P := by
    have hJU1 : JU ≤ 1 + JU := by linarith
    have h1JT : 0 ≤ 1 + JT := by linarith
    have h1JU : 0 ≤ 1 + JU := by linarith
    have hJT1 : 1 ≤ 1 + JT := by linarith
    have hJTsq : 1 + JT ≤ (1 + JT) ^ 2 := by
      calc
        1 + JT = (1 + JT) * 1 := by ring
        _ ≤ (1 + JT) * (1 + JT) :=
          mul_le_mul_of_nonneg_left hJT1 h1JT
        _ = (1 + JT) ^ 2 := by ring
    calc
      (1 + JT) * (1 + JU) * JU ≤
          (1 + JT) * (1 + JU) * (1 + JU) :=
        mul_le_mul_of_nonneg_left hJU1 (mul_nonneg h1JT h1JU)
      _ = (1 + JT) * (1 + JU) ^ 2 := by ring
      _ ≤ (1 + JT) ^ 2 * (1 + JU) ^ 2 :=
        mul_le_mul_of_nonneg_right hJTsq (sq_nonneg _)
      _ = P := rfl
  have hA : A ≤ Kw * P * JD := by
    have hraw : A ≤ JD * (Kw * (1 + JT) * JT) := by
      exact mul_le_mul hD2 hwT hWT hJD
    calc
      A ≤ JD * (Kw * (1 + JT) * JT) := hraw
      _ = Kw * ((1 + JT) * JT) * JD := by ring
      _ ≤ Kw * P * JD :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPA hKw) hJD
  have hB : B ≤ Kw * P * JD := by
    have hraw : B ≤ JU * (Kw * (1 + JT) * (1 + JU) * JD) := by
      exact mul_le_mul hU2 hwD hWD hJU
    calc
      B ≤ JU * (Kw * (1 + JT) * (1 + JU) * JD) := hraw
      _ = Kw * ((1 + JT) * (1 + JU) * JU) * JD := by ring
      _ ≤ Kw * P * JD :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPB hKw) hJD
  have hAB : A + B ≤ 2 * (Kw * P * JD) := by
    linarith
  have hraw := hpair gT gU g T U
  change covariantJetNormSq (I := I) (M := M) g 2
      (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
        metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
    C * (A + B) at hraw
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gT g T -
          metricLoweredConnectionDifferenceCorrection (I := I) (M := M) g gU g U) ≤
      C * (A + B) := hraw
    _ ≤ C * (2 * (Kw * P * JD)) :=
      mul_le_mul_of_nonneg_left hAB hC
    _ = K * P * JD := by
      simp only [K]
      ring
    _ = K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 2 *
        (1 + covariantJetNormSq (I := I) (M := M) g 3 U) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) := by
      simp only [P, JT, JU, JD]
      ring

theorem exists_metricLoweredConnectionDifference_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        (B R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let B : ℝ → ℝ := fun R => B0 0 + B1 0 + B1 0 * R
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact add_nonneg
      (add_nonneg (hB0 0 (by norm_num)) (hB1 0 (by norm_num)))
      (mul_nonneg (hB1 0 (by norm_num)) hR)
  intro gT T hT hTtie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  let J2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 T
  let D2 : ℝ := Real.sqrt J2
  have hJ2 : 0 ≤ J2 :=
    covariantJetNormSq_nonneg (I := I) (M := M) g T
  have hD2 : 0 ≤ D2 := Real.sqrt_nonneg _
  have hD2sq : D2 ^ 2 = J2 := by
    simpa only [D2] using Real.sq_sqrt hJ2
  have hJ23 : J2 ≤ covariantJetNormSq (I := I) (M := M) g 3 T := by
    simpa only [J2] using
      covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) T
  have hD2A : D2 ≤ A := by
    nlinarith only [hD2sq, hJ23, hT3, hD2, hA]
  have hD2R : D2 ≤ R := by
    have : J2 ≤ R ^ 2 := by simpa only [J2] using hT2
    nlinarith only [hD2sq, this, hD2, hR]
  have hZsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g
          (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hZtie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have hraw := hw gT g g T (0 : SmoothCcTensor g 0 2)
    hT hZsymm hTtie hZtie
    hδ_le hδ0 hδT hδ_le hδ0 hδZ
    0 A D2 A (by norm_num) hA hD2 hA
    (by
      rw [covariantJetNormSq_zero]
      norm_num)
    hT3
    (by
      rw [sub_zero]
      change J2 ≤ D2 ^ 2
      rw [hD2sq])
    (by simpa only [sub_zero] using hT3)
  have hraw' :
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        (B0 0 * A + B1 0 * D2 + B1 0 * A * D2) ^ 2 := by
    simpa only [metricLoweredConnectionDifference_self, sub_zero] using hraw
  have hB00 : 0 ≤ B0 0 := hB0 0 (by norm_num)
  have hB10 : 0 ≤ B1 0 := hB1 0 (by norm_num)
  have hmid : B1 0 * D2 ≤ B1 0 * A :=
    mul_le_mul_of_nonneg_left hD2A hB10
  have hlast : B1 0 * A * D2 ≤ B1 0 * A * R :=
    mul_le_mul_of_nonneg_left hD2R (mul_nonneg hB10 hA)
  have hlin :
      B0 0 * A + B1 0 * D2 + B1 0 * A * D2 ≤ B R * A := by
    simp only [B]
    nlinarith only [hmid, hlast]
  have hlin0 :
      0 ≤ B0 0 * A + B1 0 * D2 + B1 0 * A * D2 :=
    add_nonneg
      (add_nonneg (mul_nonneg hB00 hA) (mul_nonneg hB10 hD2))
      (mul_nonneg (mul_nonneg hB10 hA) hD2)
  exact hraw'.trans (pow_le_pow_left₀ hlin0 hlin 2)

omit [NeZero (Module.finrank ℝ E)] in
private theorem lieSecondOrder_self_le
    (g gT : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceSection (I := I) gT g) := by
  exact covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 g gT) 2

theorem deTurck_lie_term_two_coefficient_sobolev_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT) ≤
        (B R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    lieSecondOrder_pair_h2 (I := I) (M := M) hDim g
  let H2 : ℝ := Real.sqrt 2
  let B : ℝ → ℝ := fun R =>
    H2 * (B0 0 + B1 0 + B1 0 * R)
  have hH2 : 0 ≤ H2 := Real.sqrt_nonneg _
  have hH2sq : H2 ^ 2 = (2 : ℝ) := by
    simpa only [H2] using Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hB00 : 0 ≤ B0 0 := hB0 0 (by norm_num)
  have hB10 : 0 ≤ B1 0 := hB1 0 (by norm_num)
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hH2
      (add_nonneg (add_nonneg hB00 hB10) (mul_nonneg hB10 hR))
  intro gT T hT hTtie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  let J2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 T
  let D2 : ℝ := Real.sqrt J2
  let X : ℝ := B0 0 * A + B1 0 * D2 + B1 0 * A * D2
  let L : ℝ := (B0 0 + B1 0 + B1 0 * R) * A
  have hJ2 : 0 ≤ J2 :=
    covariantJetNormSq_nonneg (I := I) (M := M) g T
  have hD2 : 0 ≤ D2 := Real.sqrt_nonneg _
  have hD2sq : D2 ^ 2 = J2 := by
    simpa only [D2] using Real.sq_sqrt hJ2
  have hJ23 : J2 ≤ covariantJetNormSq (I := I) (M := M) g 3 T := by
    simpa only [J2] using
      covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) T
  have hD2A : D2 ≤ A := by
    nlinarith only [hD2sq, hJ23, hT3, hD2, hA]
  have hD2R : D2 ≤ R := by
    have : J2 ≤ R ^ 2 := by simpa only [J2] using hT2
    nlinarith only [hD2sq, this, hD2, hR]
  have hZsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g
          (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [ccTensorBilin_zero, ccTensorBilin_zero]
  have hZtie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) ≤ X ^ 2 := by
    simpa only [X] using
      hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hZsymm hTtie hZtie
        hδ_le hδ0 hδT hδ_le hδ0 hδZ
        0 A D2 A (by norm_num) hA hD2 hA
        (by rw [covariantJetNormSq_zero]; norm_num)
        hT3
        (by
          rw [sub_zero]
          change J2 ≤ D2 ^ 2
          rw [hD2sq])
        (by simpa only [sub_zero] using hT3)
  have hbase :
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) = 0 := by
    apply le_antisymm
    · calc
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) ≤
          (Module.finrank ℝ E : ℝ) ^ 2 *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceSection (I := I) g g) :=
          lieSecondOrder_self_le (I := I) (M := M) g g
        _ = 0 := by
          rw [connectionDifferenceSection_self, covariantJetNormSq_zero, mul_zero]
    · exact covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hX0 : 0 ≤ X := by
    exact add_nonneg
      (add_nonneg (mul_nonneg hB00 hA) (mul_nonneg hB10 hD2))
      (mul_nonneg (mul_nonneg hB10 hA) hD2)
  have hXL : X ≤ L := by
    simp only [X, L]
    have hmid : B1 0 * D2 ≤ B1 0 * A :=
      mul_le_mul_of_nonneg_left hD2A hB10
    have hlast : B1 0 * A * D2 ≤ B1 0 * A * R :=
      mul_le_mul_of_nonneg_left hD2R (mul_nonneg hB10 hA)
    nlinarith only [hmid, hlast]
  have hsplit :
      deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT =
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) +
        deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g := by
    module
  rw [hsplit]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        ((deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) +
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) +
        covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * (X ^ 2 + 0) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff (le_of_eq hbase))
        (by norm_num)
    _ ≤ 2 * L ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [add_zero] using pow_le_pow_left₀ hX0 hXL 2)
        (by norm_num)
    _ = (B R * A) ^ 2 := by
      simp only [B, L]
      rw [← hH2sq]
      ring

theorem riem_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            (lieCorrectionZeroRiemann (I := I) (M := M) g gT -
              lieCorrectionZeroRiemann (I := I) (M := M) g gU) ≤
          (C * ‖ccTensorToHs (I := I) (M := M)
            g 2 (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hpair⟩ :=
    exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (lieCorrectionZeroRiemann (I := I) (M := M) g gT -
          lieCorrectionZeroRiemann (I := I) (M := M) g gU) ≤
      covariantJetNormSq (I := I) (M := M) g 2
        (lieCorrectionZeroRiemann (I := I) (M := M) g gT -
          lieCorrectionZeroRiemann (I := I) (M := M) g gU) :=
      covariantJetNormSq_mono (I := I) (M := M) g (by norm_num) _
    _ ≤ (C * ‖ccTensorToHs (I := I) (M := M)
        g 2 (2 : ℝ) (T - U)‖) ^ 2 :=
      hpair T U gT gU hTtie hUtie hTHs hUHs

/-- Changing the metric used to lower the connection adds the variation
of the reverse metric comparison times the size of the connection.
The same product rule works for both output jet orders. -/
theorem connectionDifferenceMetricLoweredTensor_increment
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ∃ P Q : ℝ → ℝ, (∀ R, 0 ≤ R → 0 ≤ P R) ∧ (∀ R, 0 ≤ R → 0 ≤ Q R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (_hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D X : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D → 0 ≤ X →
        covariantJetNormSq g 2 T ≤ R ^ 2 → covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 → covariantJetNormSq g 2 (T - U) ≤ D ^ 2 →
        covariantJetNormSq g m (metricLoweredConnectionDifference g gT g -
          metricLoweredConnectionDifference g gU g) ≤ X ^ 2 →
        covariantJetNormSq g m (connectionDifferenceMetricLoweredTensor g gT -
          connectionDifferenceMetricLoweredTensor g gU) ≤ (P R * X + Q R * A * D) ^ 2 := by
  obtain ⟨C, hC, _, hcomp⟩ := exists_operatorFieldComposition_jet_estimates hDim g 0 3 3 hm
  obtain ⟨Cr, hCr, hrev⟩ := RicciDeTurckLowOrder.reverse_slot_sobolev_two_bound g
  obtain ⟨B, hB, hb⟩ := exists_metricLoweredConnectionDifference_covariantJetNormSq_bound hDim g
  let d := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨fun R => C * (Cr * (1 + R)), fun R => C * d * B R, fun R hR => by positivity,
    fun R hR => mul_nonneg (by positivity) (hB R hR), ?_⟩
  intro gT gU T U ht hu htie huie δ hδ h0 hδT hδZ R A D X hR hA hD hX hT2 hU2 hT3 hTU hω
  have hΔ := (RicciDeTurckLowOrder.revSlot_pair_h2 g gT gU T U ht hu htie huie).trans
    (mul_le_mul_of_nonneg_left hTU (sq_nonneg _))
  rw [← mul_pow] at hΔ
  have hW := (covariantJetNormSq_mono g (by omega : m ≤ 2) _).trans
    (hb gT T ht htie hδ h0 hδT hδZ R A hR hA hT2 hT3)
  rw [connectionDifferenceMetricLoweredTensor, connectionDifferenceMetricLoweredTensor]
  refine (hcomp _ _ _ _ (d * D) (Cr * (1 + R)) (B R * A) X (by positivity)
    (by positivity) (mul_nonneg (hB R hR) hA) hX hΔ (hrev gU U hu huie R hR hU2) ?_ ?_).trans_eq
    (by ring)
  · rw [covariantJetNormSq_domDomCongrSection]
    simpa only [metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc] using hW
  · rw [← domDomCongrSection_sub, covariantJetNormSq_domDomCongrSection]
    simpa only [metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc] using hω

theorem connectionDifferenceMetricLoweredTensor_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (_hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δ)
        (_hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
        covariantJetNormSq g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq g 1
          (connectionDifferenceMetricLoweredTensor g gT -
            connectionDifferenceMetricLoweredTensor g gU) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨P, Q, hP, hQ, hpair⟩ := connectionDifferenceMetricLoweredTensor_increment hDim g (Or.inl rfl)
  obtain ⟨W0, W1, hW0, hW1, hwDiff⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨fun R => P R * W0 R, fun R => P R * W1 R + Q R,
    fun R hR => mul_nonneg (hP R hR) (hW0 R hR),
    fun R hR => add_nonneg (mul_nonneg (hP R hR) (hW1 R hR)) (hQ R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A D2 hR hA hD2 hT2 hU2 hT3 hTU2
  have hX := hwDiff gT gU g T U hT hU hTtie hUtie
    hδ_le hδ0 hδT hδ_le hδ0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  have hW0R := hW0 R hR
  have hW1R := hW1 R hR
  have h := hpair gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδZ
    R A D2 (W0 R * D2 + W1 R * A * D2) hR hA hD2 (by positivity)
    hT2 hU2 hT3 hTU2 hX
  exact h.trans_eq (by ring)

theorem connectionDifferenceMetricLoweredTensor_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (_hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δ)
        (_hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
        covariantJetNormSq g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq g 2
          (connectionDifferenceMetricLoweredTensor g gT -
            connectionDifferenceMetricLoweredTensor g gU) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨P, Q, hP, hQ, hpair⟩ := connectionDifferenceMetricLoweredTensor_increment hDim g (Or.inr rfl)
  obtain ⟨W0, W1, hW0, hW1, hwDiff⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_two_sub_tame_bound hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨fun R => P R * W0 R, fun R => P R * W1 R + Q R,
    fun R hR => mul_nonneg (hP R hR) (hW0 R hR),
    fun R hR => add_nonneg (mul_nonneg (hP R hR) (hW1 R hR)) (hQ R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3
  have hX := hwDiff gT gU g T U hT hU hTtie hUtie
    hδ_le hδ0 hδT hδ_le hδ0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hW0R := hW0 R hR
  have hW1R := hW1 R hR
  have h := hpair gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδZ
    R A D2 (W0 R * D3 + W1 R * D2 + W1 R * A * D2) hR hA hD2 (by positivity)
    hT2 hU2 hT3 hTU2 hX
  have hP' := hP R hR
  have hQ' := hQ R hR
  exact h.trans (pow_le_pow_left₀ (by positivity) (by nlinarith only [mul_nonneg hQ' hD2]) 2)

theorem exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (_hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
      covariantJetNormSq g 2
          (connectionDifferenceMetricLoweredTensor g gT) ≤
        (B R * A) ^ 2 := by
  obtain ⟨C, hC, hcomp, _⟩ := exists_operatorFieldComposition_jet_estimates hDim g 0 3 3 (Or.inr rfl)
  obtain ⟨Cr, hCr, hrev⟩ := RicciDeTurckLowOrder.reverse_slot_sobolev_two_bound g
  obtain ⟨B, hB, hb⟩ := exists_metricLoweredConnectionDifference_covariantJetNormSq_bound hDim g
  refine ⟨fun R => C * (Cr * (1 + R)) * B R,
    fun R hR => mul_nonneg (by positivity) (hB R hR), ?_⟩
  intro gT T ht htie δ hδ h0 hδT hδZ R A hR hA hT2 hT3
  rw [connectionDifferenceMetricLoweredTensor, mul_assoc (C * _)]
  refine hcomp _ _ _ _ (by positivity) (mul_nonneg (hB R hR) hA) (hrev gT T ht htie R hR hT2) ?_
  rw [covariantJetNormSq_domDomCongrSection]
  simpa only [metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc] using
    hb gT T ht htie hδ h0 hδT hδZ R A hR hA hT2 hT3

omit [NeZero (Module.finrank ℝ E)] in
/-- Lifting the connection to additional slots preserves the order of the jet. -/
theorem connectionDifferenceInsertion_jet_le
    (g gT : SmoothRiemannianMetric I M) (k m : ℕ) :
    covariantJetNormSq g m (bilinearSlotInsertionCoefficient g k
      (connectionDifferenceEndomorphism g gT)) ≤
        (Module.finrank ℝ E : ℝ) ^ k * covariantJetNormSq g m (connectionDifferenceSection gT g) := by
  rw [connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero g gT]
  exact covariantJetNormSq_bilinearSlotInsertionCoefficient_le g k _

omit [NeZero (Module.finrank ℝ E)] in
/-- The same dimension factor applies to a difference of two lifts. -/
theorem connectionDifferenceInsertion_sub_jet_le
    (g gT gU : SmoothRiemannianMetric I M) (k m : ℕ) :
    covariantJetNormSq g m (bilinearSlotInsertionCoefficient g k
      (connectionDifferenceEndomorphism g gT) -
      bilinearSlotInsertionCoefficient g k (connectionDifferenceEndomorphism g gU)) ≤
        (Module.finrank ℝ E : ℝ) ^ k *
          covariantJetNormSq g m (connectionDifferenceSection gT g - connectionDifferenceSection gU g) := by
  rw [connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero g gT,
    connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero g gU,
    ← termSlotEndoCc_sub, ← termSlotEndoCc_sub]
  exact covariantJetNormSq_bilinearSlotInsertionCoefficient_le g k _

theorem connectionDifferenceInsertion_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (_hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
      covariantJetNormSq g 2
          (bilinearSlotInsertionCoefficient g 2
            (connectionDifferenceEndomorphism g gT)) ≤
        (((Module.finrank ℝ E : ℝ)) * B R * A) ^ 2 := by
  obtain ⟨Bs, hBs, hwSelf⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_bound hDim g
  refine ⟨Bs, hBs, ?_⟩
  intro gT T hT hTtie δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
  have hw := hwSelf gT T hT hTtie hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
  refine (connectionDifferenceInsertion_jet_le g gT 2 2).trans ?_
  rw [connSec_self_h2 g gT, mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

theorem connectionDifferenceInsertion_pair_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
        covariantJetNormSq g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq g 1
          (bilinearSlotInsertionCoefficient g 2
              (connectionDifferenceEndomorphism g gT) -
            bilinearSlotInsertionCoefficient g 2
              (connectionDifferenceEndomorphism g gU)) ≤
        (((Module.finrank ℝ E : ℝ)) * B0 R * D2 +
          ((Module.finrank ℝ E : ℝ)) * B1 R * A * D2) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    connSec_pair_h1 hDim g hδ₀0 hδ₀
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  have hp := hpair gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  refine (connectionDifferenceInsertion_sub_jet_le g gT gU 2 1).trans ?_
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by ring)

theorem exists_bilinearSlotInsertionCoefficient_connectionDifferenceEndomorphism_jet_two_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (_hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δ)
        (R A D2 D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
        covariantJetNormSq g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq g 2
          (bilinearSlotInsertionCoefficient g 2
              (connectionDifferenceEndomorphism g gT) -
            bilinearSlotInsertionCoefficient g 2
              (connectionDifferenceEndomorphism g gU)) ≤
        ((Module.finrank ℝ E : ℝ) * B0 R * D3 +
          (Module.finrank ℝ E : ℝ) * B1 R * D2 +
          (Module.finrank ℝ E : ℝ) * B1 R * A * D2) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    connSec_sub_tame hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hp := hpair gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδ_le hδ0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  refine (connectionDifferenceInsertion_sub_jet_le g gT gU 2 2).trans ?_
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by ring)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
