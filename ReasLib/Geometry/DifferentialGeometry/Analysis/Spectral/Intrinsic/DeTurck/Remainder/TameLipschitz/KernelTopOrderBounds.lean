/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.ProductBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.MoserTameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.RawComponentBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RawComponentIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.ApplicationJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.PrincipalCoefficientBackgroundJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ContinuousRealization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieCoefficientApplication
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.ChartComponents
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.SecondOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.OneDimensionalVanishing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.LeibnizWindow

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq_eq_sum_component_sq_of_basis)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.TensorMetric
  (coframeS coframeS_apply exists_tangent_orthonormalBasisRS_with_norm_sum fiberNormSqComponent
   gFrame_adjoint_parseval_le riemannianFiberNormSq riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (ccTensor02Symm domDomCongrSection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

open Analysis.Parabolic.TensorSpectral

private lemma sum_antidiagonalTupleGrid_eq_boundedFactorGridWindow (b : ℕ → ℝ) {K W : ℕ} (hW : W ≤ K + 1) :
    ∑ k ∈ Finset.range W, Combinatorics.antidiagonalTupleGrid b k =
      Combinatorics.boundedFactorGridWindow b K W := by
  rw [Combinatorics.boundedFactorGridWindow]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  exact Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b (by omega)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem operatorFieldComposition_capped_grid_bound (g₀ : SmoothRiemannianMetric I M)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (core : SmoothCcTensor g₀ 3 4) (W23 : SmoothCcTensor g₀ 2 3)
    (CA : ℕ → ℝ) (hCA_nn : ∀ j, 0 ≤ CA j) {fr : ℝ} (hfr : 0 ≤ fr)
    {i l : ℕ} (hl : l ≤ i) (x : M)
    (hcore : ∀ n, n ≤ l → riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
      ((iteratedCovGrad (I := I) g₀ 3 4 n core).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.boundedFactorGridWindow b (i + 1) (n + 2))
    (hW : ∀ m, m ≤ l → riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
      ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x) ≤
      fr * CA m * Combinatorics.boundedFactorGridWindow b (i + 1) (m + 2)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 4 l
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 4 core W23)).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) l *
          ∑ n ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1 - n),
            fr ^ 3 * CA n * CA m *
              Combinatorics.windowPairCellCount (n + 2) (m + 2)) *
        Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
    (I := I) (M := M) g₀ l 2 3 4 core W23 x) ?_
  have hwin_nn : ∀ K W : ℕ, 0 ≤ Combinatorics.boundedFactorGridWindow b K W :=
    fun K W => Combinatorics.boundedFactorGridWindow_nonneg b hb K W
  have hterm : ∀ n ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
          ((iteratedCovGrad (I := I) g₀ 3 4 n core).toSection x) *
        ∑ m ∈ Finset.range (l + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
            ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x) ≤
      (∑ m ∈ Finset.range (l + 1 - n),
        fr ^ 3 * CA n * CA m *
          Combinatorics.windowPairCellCount (n + 2) (m + 2)) *
        Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h1 := hcore n (by omega)
    have h2 : (∑ m ∈ Finset.range (l + 1 - n),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
          ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x)) ≤
        ∑ m ∈ Finset.range (l + 1 - n),
          fr * CA m * Combinatorics.boundedFactorGridWindow b (i + 1) (m + 2) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      exact hW m (by omega)
    have hprod : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + n) x
          ((iteratedCovGrad (I := I) g₀ 3 4 n core).toSection x) *
        (∑ m ∈ Finset.range (l + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + m) x
            ((iteratedCovGrad (I := I) g₀ 2 3 m W23).toSection x)) ≤
        (fr ^ 2 * CA n * Combinatorics.boundedFactorGridWindow b (i + 1) (n + 2)) *
          ∑ m ∈ Finset.range (l + 1 - n),
            fr * CA m * Combinatorics.boundedFactorGridWindow b (i + 1) (m + 2) :=
      mul_le_mul h1 h2
        (Finset.sum_nonneg (fun m _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (3 + m) x _))
        (mul_nonneg (mul_nonneg (pow_nonneg hfr 2) (hCA_nn n)) (hwin_nn (i + 1) (n + 2)))
    refine le_trans hprod ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    have hww := Combinatorics.boundedFactorGridWindow_mul_le b hb (i + 1) (n + 2) (m + 2)
      (by omega) (by omega)
    have hmono : Combinatorics.boundedFactorGridWindow b (i + 1) ((n + 2) + (m + 2) - 1) ≤
        Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) :=
      Combinatorics.boundedFactorGridWindow_mono b hb (le_refl (i + 1)) (by omega)
    have hc_nn : (0 : ℝ) ≤ fr ^ 3 * CA n * CA m :=
      mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m)
    calc (fr ^ 2 * CA n * Combinatorics.boundedFactorGridWindow b (i + 1) (n + 2)) *
            (fr * CA m * Combinatorics.boundedFactorGridWindow b (i + 1) (m + 2))
        = (fr ^ 3 * CA n * CA m) *
            (Combinatorics.boundedFactorGridWindow b (i + 1) (n + 2) *
              Combinatorics.boundedFactorGridWindow b (i + 1) (m + 2)) := by ring
      _ ≤ (fr ^ 3 * CA n * CA m) *
            (Combinatorics.windowPairCellCount (n + 2) (m + 2) *
              Combinatorics.boundedFactorGridWindow b (i + 1) ((n + 2) + (m + 2) - 1)) :=
          mul_le_mul_of_nonneg_left hww hc_nn
      _ ≤ (fr ^ 3 * CA n * CA m) *
            (Combinatorics.windowPairCellCount (n + 2) (m + 2) *
              Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono
              (Combinatorics.windowPairCellCount_nonneg (n + 2) (m + 2)))
            hc_nn
      _ = fr ^ 3 * CA n * CA m *
            Combinatorics.windowPairCellCount (n + 2) (m + 2) *
            Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (diagonalGridGrowthFactor_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)

private lemma coeff_mul_sqrt_eq_sqrt_sq_mul {c X w : ℝ} (hc : 0 ≤ c) :
    c * Real.sqrt (X * w) = Real.sqrt ((c ^ 2 * X) * w) := by
  rw [show (c ^ 2 * X) * w = c ^ 2 * (X * w) from by ring]
  rw [Real.sqrt_mul (sq_nonneg c) (X * w), Real.sqrt_sq hc]

private lemma sqrt_le_coeff_mul_sqrt {A c B : ℝ} (hA : A ≤ c ^ 2 * B) (hc : 0 ≤ c) :
    Real.sqrt A ≤ c * Real.sqrt B := by
  refine le_trans (Real.sqrt_le_sqrt hA) ?_
  rw [Real.sqrt_mul (sq_nonneg c) B, Real.sqrt_sq hc]

private lemma three_remainder_young_bound {T e btop c1 c2 c3 w : ℝ}
    (hbtop : 0 ≤ btop) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hT0 : 0 ≤ T)
    (hT : Real.sqrt T ≤ e * Real.sqrt btop
      + (Real.sqrt (c1 * w) + Real.sqrt (c2 * w) + Real.sqrt (c3 * w))) :
    T ≤ (3 / 2) * e ^ 2 * btop + 9 * (c1 + c2 + c3) * w := by
  set u : ℝ := e * Real.sqrt btop with hu_def
  set v : ℝ := Real.sqrt (c1 * w) + Real.sqrt (c2 * w) + Real.sqrt (c3 * w) with hv_def
  have hu0 : 0 ≤ u := mul_nonneg he (Real.sqrt_nonneg _)
  have hv0 : 0 ≤ v := by
    have := Real.sqrt_nonneg (c1 * w)
    have := Real.sqrt_nonneg (c2 * w)
    have := Real.sqrt_nonneg (c3 * w)
    linarith
  have hTuv : T ≤ (u + v) ^ 2 := by
    have hsq : Real.sqrt T ^ 2 ≤ (u + v) ^ 2 := by
      nlinarith [hT, Real.sqrt_nonneg T]
    rw [Real.sq_sqrt hT0] at hsq
    exact hsq
  have hyoung := DifferentialGeometry.Analysis.add_sq_le_young u v (1 / 2) (by norm_num)
  have hu2 : u ^ 2 = e ^ 2 * btop := by
    rw [hu_def, mul_pow, Real.sq_sqrt hbtop]
  have hv2 : v ^ 2 ≤ 3 * (c1 * w + c2 * w + c3 * w) := by
    have h1 : Real.sqrt (c1 * w) ^ 2 = c1 * w := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (c2 * w) ^ 2 = c2 * w := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (c3 * w) ^ 2 = c3 * w := Real.sq_sqrt (by positivity)
    rw [hv_def]
    nlinarith only [h1, h2, h3,
      sq_nonneg (Real.sqrt (c1 * w) - Real.sqrt (c2 * w)),
      sq_nonneg (Real.sqrt (c1 * w) - Real.sqrt (c3 * w)),
      sq_nonneg (Real.sqrt (c2 * w) - Real.sqrt (c3 * w))]
  have hinv : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  rw [hinv] at hyoung
  calc T ≤ (u + v) ^ 2 := hTuv
    _ ≤ (1 + 1 / 2) * u ^ 2 + (1 + 2) * v ^ 2 := hyoung
    _ ≤ (3 / 2) * e ^ 2 * btop + 9 * (c1 + c2 + c3) * w := by
        rw [hu2]
        nlinarith [hv2]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metricComparisonEndomorphism_frame_sum_sq (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (d : Fin n → ℝ)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    g.inner x (∑ j, d j • e j) (∑ l, d l • e l) = ∑ j, d j ^ 2 := by
  classical
  have hbil : g.inner x (∑ j, d j • e j) (∑ l, d l • e l)
      = ∑ j, ∑ l, (d j * d l) * g.inner x (e j) (e l) := by
    rw [show g.inner x (∑ j, d j • e j) = ∑ j, d j • g.inner x (e j) from by
      rw [map_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); rw [map_smul]]
    rw [sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_smul, smul_eq_mul]; ring
  rw [hbil]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single j]
  · rw [horth j j, ite_eq_left rfl, mul_one]; ring
  · intro l _ hl; rw [horth j l, ite_eq_right (fun h => hl h.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h
private lemma sum_fin_one_function {α : Type*} [AddCommMonoid α] {n : ℕ} (f : (Fin 1 → Fin n) → α) :
    ∑ K : Fin 1 → Fin n, f K = ∑ k : Fin n, f (fun _ => k) := by
  classical
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) f (fun k => f (fun _ => k)) ?_
  intro K
  refine congrArg f ?_
  funext i
  rw [Subsingleton.elim i 0]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_operatorFieldComposition_sharpFlatEndoCc_contravariantSlot_op_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ₀ δ : ℝ} (hδ₀ : δ₀ < 1) (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (c : ℕ) (D : SmoothCcTensor g₀ 1 c) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 c x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 c D
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc
            (I := I) g₀ g₁)).toSection x) ≤
      (1 / (1 - δ₀)) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 c x (D.toSection x) := by
  classical
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have h1δ₀ : (0 : ℝ) < 1 - δ₀ := by linarith
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hexpand, hrepr02⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g₀ 0 2 x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hWop : ∀ u : TangentSpace I x,
      g₀.inner x (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I)
        g₀ g₁ x u)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u) ≤
      (1 / (1 - δ₀)) ^ 2 * g₀.inner x u u := by
    intro u
    have hs := DifferentialGeometry.Analysis.Sobolev.TensorHilbert.sqrt_inner_metricComparisonEndomorphism_le
      (I := I) (M := M) g₀ g₁
      (fun y => ccTensorBilinSymm (I := I) g₀ P y) htie
      (show δ < 1 from by linarith) hδ0 hbound x u
    have h0T : 0 ≤ g₀.inner x
      (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x u)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u) :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x _
    have h0u : 0 ≤ g₀.inner x u u :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hinv : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
      rw [div_le_div_iff₀ h1δ h1δ₀]
      linarith
    have hsq := Real.sq_sqrt h0T
    have hsqu := Real.sq_sqrt h0u
    have h1 : Real.sqrt (g₀.inner x
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u)) ≤
        (1 / (1 - δ₀)) * Real.sqrt (g₀.inner x u u) :=
      le_trans hs (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))
    calc g₀.inner x
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
            u)
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
            u)
        = Real.sqrt (g₀.inner x
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u)
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u)) ^ 2 :=
          hsq.symm
      _ ≤ ((1 / (1 - δ₀)) * Real.sqrt (g₀.inner x u u)) ^ 2 :=
          by nlinarith [h1, Real.sqrt_nonneg (g₀.inner x
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u)
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u))]
      _ = (1 / (1 - δ₀)) ^ 2 * g₀.inner x u u := by
          rw [mul_pow, hsqu]
  rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 1 1 c D
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀ g₁) x]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 1 c x _ e bse hnE hbse
    horth]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 1 c x
    (D.toSection x) e bse hnE hbse horth]
  have hcomp : ∀ (K : Fin 1 → Fin n) (J : Fin c → Fin n),
      fiberNormSqComponent (I := I) (M := M) g₀ x 1 c
          (show TensorRSSpace 1 c I x from
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace c I x from D.toSection x).comp
              (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
                (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
                  g₁).toSection x)) n e K J =
        ∑ Pf : Fin 1 → Fin n,
          fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
              ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
                g₁).toSection x) n e K Pf *
            fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e Pf J :=
    fun K J => fiberNormSqComponent_comp (I := I) (M := M) g₀ 1 1 c x
      (D.toSection x) ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc
        (I := I) g₀ g₁).toSection x)
      e bse hbse horth K J
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun K _ =>
    Finset.sum_congr rfl (fun J _ => by rw [hcomp K J])))) ?_
  rw [Finset.sum_comm]
  rw [show (∑ K : Fin 1 → Fin n, ∑ J : Fin c → Fin n,
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e K J) ^ 2) =
    ∑ J : Fin c → Fin n, ∑ K : Fin 1 → Fin n,
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e K J) ^ 2 from
    Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun J _ => ?_)
  set y : Fin n → ℝ := fun p =>
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e (fun _ => p) J
    with hy_def
  set u : TangentSpace I x := ∑ p : Fin n, y p • e p with hu_def
  have hsfe_val : ∀ K Pf : Fin 1 → Fin n,
      fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
            g₁).toSection x) n e K Pf =
        g₀.inner x (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
          (I := I) g₀ g₁ x (e (K 0))) (e (Pf 0)) := by
    intro K Pf
    rw [fiberNormSqComponent_sharpFlatEndoCc (I := I) (M := M) g₀ g₁ x e K Pf]
    rw [DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism_apply (I := I) g₀ g₁ x
      (e (K 0))]
  have hinner_sum : ∀ K : Fin 1 → Fin n,
      (∑ Pf : Fin 1 → Fin n,
        fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
            ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
              g₁).toSection x) n e K Pf *
          fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e Pf J) =
      g₀.inner x u (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
        (I := I) g₀ g₁ x (e (K 0))) := by
    intro K
    rw [sum_fin_one_function (fun Pf : Fin 1 → Fin n =>
      fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
            g₁).toSection x) n e K Pf *
        fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e Pf J)]
    rw [hu_def]
    rw [show g₀.inner x (∑ p : Fin n, y p • e p)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          (e (K 0))) =
      ∑ p : Fin n, y p * g₀.inner x (e p)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          (e (K 0))) from by
      rw [show g₀.inner x (∑ p : Fin n, y p • e p) =
          ∑ p : Fin n, y p • g₀.inner x (e p) from by
        rw [map_sum]; exact Finset.sum_congr rfl (fun p _ => by rw [map_smul])]
      rw [sum_apply]
      exact Finset.sum_congr rfl (fun p _ => by
        rw [smul_apply, smul_eq_mul])]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hsfe_val K (fun _ => p)]
    rw [g₀.symm x (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I)
      g₀ g₁ x (e (K 0))) (e p)]
    rw [hy_def]
    ring
  rw [Finset.sum_congr rfl (fun K (_ : K ∈ Finset.univ) => by rw [hinner_sum K] :
    ∀ K ∈ Finset.univ, ((∑ Pf : Fin 1 → Fin n,
      fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
            g₁).toSection x) n e K Pf *
        fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e Pf J) ^ 2) =
      (g₀.inner x u (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
        (I := I) g₀ g₁ x (e (K 0)))) ^ 2)]
  rw [sum_fin_one_function (fun K : Fin 1 → Fin n =>
    (g₀.inner x u (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I)
      g₀ g₁ x (e (K 0)))) ^ 2)]
  refine le_trans (gFrame_adjoint_parseval_le (I := I) (M := M) g₀ x
    (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x)
      ((1 / (1 - δ₀)) ^ 2) (by positivity)
    hWop e hpars u) ?_
  rw [hu_def, metricComparisonEndomorphism_frame_sum_sq (I := I) (M := M) g₀ x e y horth]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  rw [sum_fin_one_function (fun K : Fin 1 → Fin n =>
    (fiberNormSqComponent (I := I) (M := M) g₀ x 1 c (D.toSection x) n e K J) ^ 2)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPermutation_coframeS (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (d : ℕ) (ρ : Equiv.Perm (Fin d))
    (Q : Fin d → Fin n) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ x
        (coframeS (I := I) (M := M) g x d e Q) =
      coframeS (I := I) (M := M) g x d e (fun k => Q (ρ.symm k)) := by
  classical
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun z => ?_)
  beta_reduce
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM_apply (I := I) ρ x
    (coframeS (I := I) (M := M) g x d e Q)]
  rw [Tensor0SSpace.toModel_ofModel]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have h1 : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x d e Q)
        (fun i => z (ρ i)) =
      coframeS (I := I) (M := M) g x d e Q (fun i => z (ρ i)) := rfl
  have h2 : Tensor0SSpace.toModel
        (coframeS (I := I) (M := M) g x d e (fun k => Q (ρ.symm k))) z =
      coframeS (I := I) (M := M) g x d e (fun k => Q (ρ.symm k)) z := rfl
  rw [h1, h2, coframeS_apply (I := I) (M := M) g x d e Q (fun i => z (ρ i)),
    coframeS_apply (I := I) (M := M) g x d e (fun k => Q (ρ.symm k)) z]
  refine Fintype.prod_equiv ρ _ _ (fun a => ?_)
  rw [Equiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_comp_slotPermutation (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (d s : ℕ)
    (A : Tensor0SSpace d I x →L[ℝ] Tensor0SSpace s I x) (ρ : Equiv.Perm (Fin d))
    (Q : Fin d → Fin n) (L : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x d s
        (show TensorRSSpace d s I x from
          A.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ x))
        n e Q L =
      fiberNormSqComponent (I := I) (M := M) g x d s
        (show TensorRSSpace d s I x from A) n e (fun k => Q (ρ.symm k)) L := by
  have hread : fiberNormSqComponent (I := I) (M := M) g x d s
        (show TensorRSSpace d s I x from
          A.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ x))
        n e Q L =
      Tensor0SSpace.toModel
        (A (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ x
          (coframeS (I := I) (M := M) g x d e Q)))
        (fun k => e (L k)) := by
    unfold fiberNormSqComponent coframeS
    rfl
  have hread2 : fiberNormSqComponent (I := I) (M := M) g x d s
        (show TensorRSSpace d s I x from A) n e (fun k => Q (ρ.symm k)) L =
      Tensor0SSpace.toModel
        (A (coframeS (I := I) (M := M) g x d e (fun k => Q (ρ.symm k))))
        (fun k => e (L k)) := by
    unfold fiberNormSqComponent coframeS
    rfl
  rw [hread, hread2, slotPermutation_coframeS (I := I) (M := M) g x e d ρ Q]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_half_combination (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (A B C D : Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x)
    (Q : Fin 4 → Fin n) (L : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x 4 2
        (show TensorRSSpace 4 2 I x from ((1 : ℝ) / 2) • (A + B - C - D)) n e Q L =
      (1 / 2 : ℝ) *
        (fiberNormSqComponent (I := I) (M := M) g x 4 2
            (show TensorRSSpace 4 2 I x from A) n e Q L
          + fiberNormSqComponent (I := I) (M := M) g x 4 2
            (show TensorRSSpace 4 2 I x from B) n e Q L
          - fiberNormSqComponent (I := I) (M := M) g x 4 2
            (show TensorRSSpace 4 2 I x from C) n e Q L
          - fiberNormSqComponent (I := I) (M := M) g x 4 2
            (show TensorRSSpace 4 2 I x from D) n e Q L) := by
  unfold fiberNormSqComponent
  simp only [smul_apply, sub_apply, add_apply, Tensor0SSpace.eval_smul,
    Tensor0SSpace.eval_sub, Tensor0SSpace.eval_add, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma ricciCometricFourTrace_frame_operator_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (V : (Fin 4 → Fin n) → ℝ) :
    ∑ L : Fin 2 → Fin n,
        (∑ Q : Fin 4 → Fin n, V Q *
          fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
            (show TensorRSSpace 4 2 I x from
              DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCLM
                (I := I) g₁ x)
            n e Q L) ^ 2 ≤
      (4 * ∑ a : Fin n, ∑ b : Fin n,
          (g₀.inner x (e a)
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
              (I := I) g₀ g₁ x (e b))) ^ 2) *
        ∑ Q : Fin 4 → Fin n, (V Q) ^ 2 := by
  classical
  set T : Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
    DeTurck.cometricDoubleTraceFib (I := I) g₁ 2 x with hT_def
  set HS : ℝ := ∑ a : Fin n, ∑ b : Fin n,
    (g₀.inner x (e a)
      (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
        (I := I) g₀ g₁ x (e b))) ^ 2 with hHS_def
  set SV : ℝ := ∑ Q : Fin 4 → Fin n, (V Q) ^ 2 with hSV_def
  have hSV_nn : 0 ≤ SV := Finset.sum_nonneg (fun Q _ => sq_nonneg _)
  have hsingle : ∀ (ρ : Equiv.Perm (Fin 4)),
      ∑ L : Fin 2 → Fin n,
          (∑ Q : Fin 4 → Fin n, V Q *
            fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) ρ x))
              n e Q L) ^ 2 ≤ HS * SV := by
    intro ρ
    set ψ : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
      Equiv.arrowCongr ρ (Equiv.refl (Fin n)) with hψ_def
    have hψ_apply : ∀ (Q : Fin 4 → Fin n) (k : Fin 4), ψ Q k = Q (ρ.symm k) := by
      intro Q k
      rfl
    have hreindex : ∀ L : Fin 2 → Fin n,
        (∑ Q : Fin 4 → Fin n, V Q *
          fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
            (show TensorRSSpace 4 2 I x from
              T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                (I := I) ρ x))
            n e Q L) =
        ∑ Q' : Fin 4 → Fin n, V (ψ.symm Q') *
          fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
            (show TensorRSSpace 4 2 I x from T) n e Q' L := by
      intro L
      refine Fintype.sum_equiv ψ _ _ (fun Q => ?_)
      rw [fiberNormSqComponent_comp_slotPermutation (I := I) (M := M) g₀ x e 4 2 T ρ Q L]
      rw [Equiv.symm_apply_apply]
      have hfun : (fun k => Q (ρ.symm k)) = ψ Q := by
        funext k
        rw [hψ_apply Q k]
      rw [hfun]
    have happ := DeTurck.sum_sq_cometricDoubleTraceFib_le g₀ g₁ 2 x e horth
      (fun Q' => V (ψ.symm Q'))
    have hVsq : (∑ Q' : Fin 4 → Fin n, (V (ψ.symm Q')) ^ 2) = SV := by
      rw [hSV_def]
      exact Equiv.sum_comp ψ.symm (fun Q => (V Q) ^ 2)
    rw [Finset.sum_congr rfl (fun L _ => by rw [hreindex L])]
    rw [← hT_def] at happ
    rw [hVsq] at happ
    simpa only [hHS_def, DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism_apply,
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.inverseMetricSharpFib_g0FlatCLM_eq_metricSharp] using happ
  have hcomb : ∀ L : Fin 2 → Fin n,
      (∑ Q : Fin 4 → Fin n, V Q *
        fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCLM
              (I := I) g₁ x)
          n e Q L) =
      (1 / 2 : ℝ) *
        ((∑ Q : Fin 4 → Fin n, V Q *
            fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) perm40231 x)) n e Q L)
          + (∑ Q : Fin 4 → Fin n, V Q *
            fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) perm40321 x)) n e Q L)
          - (∑ Q : Fin 4 → Fin n, V Q *
            fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) perm42301 x)) n e Q L)
          - (∑ Q : Fin 4 → Fin n, V Q *
            fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from T) n e Q L)) := by
    intro L
    have hpt : ∀ Q : Fin 4 → Fin n,
        V Q * fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCLM
              (I := I) g₁ x)
          n e Q L =
        (1 / 2 : ℝ) *
          (V Q * fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) perm40231 x)) n e Q L
            + V Q * fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) perm40321 x)) n e Q L
            - V Q * fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                  (I := I) perm42301 x)) n e Q L
            - V Q * fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from T) n e Q L) := by
      intro Q
      rw [ricciCometricFourTraceCLM]
      rw [fiberNormSqComponent_half_combination (I := I) (M := M) g₀ x e _ _ _ _ Q L]
      ring
    rw [Finset.sum_congr rfl (fun Q _ => hpt Q)]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hquad : ∀ w1 w2 w3 w4 : ℝ,
      ((1 / 2 : ℝ) * (w1 + w2 - w3 - w4)) ^ 2 ≤ w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 := by
    intro w1 w2 w3 w4
    nlinarith [sq_nonneg (w1 - w2), sq_nonneg (w1 + w3), sq_nonneg (w1 + w4),
      sq_nonneg (w2 + w3), sq_nonneg (w2 + w4), sq_nonneg (w3 - w4)]
  calc ∑ L : Fin 2 → Fin n,
        (∑ Q : Fin 4 → Fin n, V Q *
          fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
            (show TensorRSSpace 4 2 I x from
              DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCLM
                (I := I) g₁ x)
            n e Q L) ^ 2
      ≤ ∑ L : Fin 2 → Fin n,
          ((∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from
                  T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                    (I := I) perm40231 x)) n e Q L) ^ 2
            + (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from
                  T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                    (I := I) perm40321 x)) n e Q L) ^ 2
            + (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from
                  T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                    (I := I) perm42301 x)) n e Q L) ^ 2
            + (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from T) n e Q L) ^ 2) := by
        refine Finset.sum_le_sum (fun L _ => ?_)
        rw [hcomb L]
        exact hquad _ _ _ _
    _ = (∑ L : Fin 2 → Fin n,
            (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from
                  T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                    (I := I) perm40231 x)) n e Q L) ^ 2)
          + (∑ L : Fin 2 → Fin n,
            (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from
                  T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                    (I := I) perm40321 x)) n e Q L) ^ 2)
          + (∑ L : Fin 2 → Fin n,
            (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from
                  T.comp (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM
                    (I := I) perm42301 x)) n e Q L) ^ 2)
          + (∑ L : Fin 2 → Fin n,
            (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from T) n e Q L) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ HS * SV + HS * SV + HS * SV + HS * SV := by
        have h1 := hsingle perm40231
        have h2 := hsingle perm40321
        have h3 := hsingle perm42301
        have h4 : ∑ L : Fin 2 → Fin n,
            (∑ Q : Fin 4 → Fin n, V Q *
              fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
                (show TensorRSSpace 4 2 I x from T) n e Q L) ^ 2 ≤ HS * SV := by
          have happ := DeTurck.sum_sq_cometricDoubleTraceFib_le g₀ g₁ 2 x e horth V
          rw [← hT_def] at happ
          simpa only [hHS_def, DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism_apply,
            DifferentialGeometry.Analysis.Sobolev.TensorHilbert.inverseMetricSharpFib_g0FlatCLM_eq_metricSharp] using happ
        exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = (4 * HS) * SV := by ring

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_operatorFieldComposition_ricciCometricFourTraceCastG0_corner_op_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ₀ δ : ℝ} (hδ₀ : δ₀ < 1) (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (i : ℕ) (U : SmoothCcTensor g₀ 2 (4 + i)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
              (I := I) g₀ g₁) i i) U).toSection x) ≤
      4 * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + i) x (U.toSection x) := by
  classical
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have h1δ₀ : (0 : ℝ) < 1 - δ₀ := by linarith
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hexpand, hrepr02⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g₀ 0 2 x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hWop : ∀ u : TangentSpace I x,
      g₀.inner x (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I)
        g₀ g₁ x u)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u) ≤
      (1 / (1 - δ₀)) ^ 2 * g₀.inner x u u := by
    intro u
    have hs := DifferentialGeometry.Analysis.Sobolev.TensorHilbert.sqrt_inner_metricComparisonEndomorphism_le
      (I := I) (M := M) g₀ g₁
      (fun y => ccTensorBilinSymm (I := I) g₀ P y) htie
      (show δ < 1 from by linarith) hδ0 hbound x u
    have h0T : 0 ≤ g₀.inner x
      (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x u)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u) :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x _
    have h0u : 0 ≤ g₀.inner x u u :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hinv : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
      rw [div_le_div_iff₀ h1δ h1δ₀]
      linarith
    have hsq := Real.sq_sqrt h0T
    have hsqu := Real.sq_sqrt h0u
    have h1 : Real.sqrt (g₀.inner x
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
          u)) ≤
        (1 / (1 - δ₀)) * Real.sqrt (g₀.inner x u u) :=
      le_trans hs (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))
    calc g₀.inner x
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
            u)
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁ x
            u)
        = Real.sqrt (g₀.inner x
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u)
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u)) ^ 2 :=
          hsq.symm
      _ ≤ ((1 / (1 - δ₀)) * Real.sqrt (g₀.inner x u u)) ^ 2 :=
          by nlinarith [h1, Real.sqrt_nonneg (g₀.inner x
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u)
            (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) g₀ g₁
              x u))]
      _ = (1 / (1 - δ₀)) ^ 2 * g₀.inner x u u := by
          rw [mul_pow, hsqu]
  have hHS : (∑ a : Fin n, ∑ b : Fin n,
      (g₀.inner x (e a)
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
          (I := I) g₀ g₁ x (e b))) ^ 2) ≤
      (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2 := by
    rw [Finset.sum_comm]
    have hcol : ∀ b : Fin n,
        (∑ a : Fin n, (g₀.inner x (e a)
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
            (I := I) g₀ g₁ x (e b))) ^ 2) ≤ (1 / (1 - δ₀)) ^ 2 := by
      intro b
      have hp := hpars (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
        (I := I) g₀ g₁ x (e b))
      rw [hp]
      refine le_trans (hWop (e b)) ?_
      rw [horth b b, ite_eq_left rfl, mul_one]
    calc (∑ b : Fin n, ∑ a : Fin n, (g₀.inner x (e a)
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
            (I := I) g₀ g₁ x (e b))) ^ 2)
        ≤ ∑ _b : Fin n, (1 / (1 - δ₀)) ^ 2 := Finset.sum_le_sum (fun b _ => hcol b)
      _ = (n : ℝ) * (1 / (1 - δ₀)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2 := by rw [hnE]
  have hA : ∀ V : (Fin 4 → Fin n) → ℝ,
      ∑ L : Fin 2 → Fin n,
          (∑ Q : Fin 4 → Fin n, V Q *
            fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
              (show TensorRSSpace 4 2 I x from
                (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
                  (Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
                    (I := I) g₀ g₁).toSection x)) n e Q L) ^ 2 ≤
        (4 * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) *
          ∑ Q : Fin 4 → Fin n, (V Q) ^ 2 := by
    intro V
    have h := ricciCometricFourTrace_frame_operator_bound (I := I) (M := M) g₀ g₁ x e horth V
    refine le_trans (le_of_eq ?_) (le_trans h ?_)
    · rfl
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun Q _ => sq_nonneg _))
      calc 4 * ∑ a : Fin n, ∑ b : Fin n,
            (g₀.inner x (e a)
              (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism
                (I := I) g₀ g₁ x (e b))) ^ 2
          ≤ 4 * ((Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) :=
            mul_le_mul_of_nonneg_left hHS (by norm_num)
        _ = 4 * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2 := by ring
  rw [operatorFieldApplicationLeibnizPsi_diag]
  exact riemannianFiberNormSq_comp_slotExtendIter_le_of_frame g₀ x e bse hnE hbse horth
    2 4 2 i
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
      (I := I) g₀ g₁) U _ hA

theorem linearizedRicciConnectionDifferenceOrder0CoeffField_pointwise_tame_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ}
    (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g₀ g₁)).toSection x) ≤
          ((21 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
            + K i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  have h1δ : (0 : ℝ) < 1 - δ₀ := by linarith
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set d : ℝ := 1 / (1 - δ₀) with hd_def
  have hd : 0 ≤ d := by positivity
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨Ktop0, hKtop0_nn, Kc, hKc_nn, hTS⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_topOrderSeparated_le (I := I) (M := M) g₀ hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciCometricFourTraceCastG0_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    ricciOrderZeroKernel_grid_uniform (I := I) (M := M) hδ₀
  set Qq : ℕ → ℝ := fun i => diagonalGridGrowthFactor (E := E) i *
    ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (i + 1 - n),
      fr ^ 3 * CA n * CA m * Combinatorics.windowPairCellCount (n + 2) (m + 2) with hQq_def
  have hQq_nn : ∀ i, 0 ≤ Qq i := by
    intro i
    refine mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) i) ?_
    refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun m _ => ?_))
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m))
      (Combinatorics.windowPairCellCount_nonneg (n + 2) (m + 2))
  set Clow : ℕ → ℝ := fun i => (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
    ∑ k ∈ Finset.range i,
      C4 (i - k) * CK k * Combinatorics.windowPairCellCount (i - k + 1) (k + 3) with hClow_def
  have hClow_nn : ∀ i, 0 ≤ Clow i := by
    intro i
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (diagonalGridGrowthFactor_nonneg (E := E) i)) ?_
    refine Finset.sum_nonneg (fun k _ => ?_)
    exact mul_nonneg (mul_nonneg (hC4_nn (i - k)) (hCK_nn k))
      (Combinatorics.windowPairCellCount_nonneg (i - k + 1) (k + 3))
  set Kfun : ℕ → ℝ := fun i => 9 * (144 * fr * d ^ 2 * Qq i
    + 16 * fr ^ 2 * d ^ 2 * (Kc (i + 1) * ((i : ℝ) + 1)) + Clow i) with hKfun_def
  have hKfun_nn : ∀ i, 0 ≤ Kfun i := by
    intro i
    have h1 := hQq_nn i
    have h2 := hKc_nn (i + 1)
    have h3 := hClow_nn i
    have h4 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    simp only [hKfun_def]
    positivity
  refine ⟨Kfun, hKfun_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set w : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hw_def
  have hw_nn : 0 ≤ w := Combinatorics.boundedFactorGridWindow_nonneg b hb_nn (i + 1) (i + 3)
  have hbtop_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x _
  have hAgrid : ∀ n : ℕ, n ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 1 2 n
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA n * Combinatorics.boundedFactorGridWindow b (i + 1) (n + 2) :=
    fun n hn => le_trans (hCA g₁ P htie hδ_le hδ0 hbound n x)
      (mul_le_mul_of_nonneg_left
        (le_of_eq (sum_antidiagonalTupleGrid_eq_boundedFactorGridWindow b (show n + 2 ≤ (i + 1) + 1 from by omega)))
        (hCA_nn n))
  have hcore : ∀ n, n ≤ i →
      riemannianFiberNormSq g₀ 3 (4 + n) x
        ((iteratedCovGrad g₀ 3 4 n
          (connectionDifferenceContravariantInsertionField
            g₀ g₁)).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.boundedFactorGridWindow b (i + 1) (n + 2) := by
    intro n hn
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le g₀ g₁ n x) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hAgrid n (by omega)) (by positivity)
  have hWinner : ∀ m, m ≤ i →
      riemannianFiberNormSq g₀ 2 (3 + m) x
        ((iteratedCovGrad g₀ 2 3 m
          (connectionDifferenceContrInsertionInnerField
            g₀ g₁)).toSection x) ≤
      fr * CA m * Combinatorics.boundedFactorGridWindow b (i + 1) (m + 2) := by
    intro m hm
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContrInsertionInnerField_le g₀ g₁ m x) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hAgrid m (by omega)) hfr
  have hquad := riemannianFiberNormSq_iteratedCovGrad_ricciConnectionDifferenceQuadraticKernel_le
    g₀ g₁ i x (Q := Qq i * w) (by
      intro W hW
      refine operatorFieldComposition_capped_grid_bound g₀ b hb_nn _ W CA hCA_nn hfr
        (le_refl i) x hcore ?_
      intro m hm
      rw [hW m x]
      exact hWinner m hm)
  have hrkval : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.raisedKoszul (I := I) g₀
          g₁)).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) := by
    exact riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le g₀ g₁ P htie (i + 1) x
  have hres : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀) -
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + (i + 1))
          (iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.raisedKoszul (I := I) g₀ g₁))
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
            g₁)).toSection x) ≤
      (Kc (i + 1) * ((i : ℝ) + 1)) * w := by
    refine le_trans ((hTS g₁ P htie hδ_le hδ0 hbound (i + 1) x).2) ?_
    have hcell : ∀ k ∈ Finset.range (i + 1),
        b (i + 1 - k) * Combinatorics.antidiagonalTupleGrid b (k + 1) ≤ w := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b
        (show k + 1 ≤ i + 1 from by omega)]
      refine le_trans (Combinatorics.single_factor_mul_boundedFactorGrid_le b hb_nn
        (K := i + 1) (k + 1) (i + 1 - k) (by omega) (by omega)) ?_
      rw [show (k + 1) + (i + 1 - k) = i + 2 from by omega, hw_def]
      exact Combinatorics.boundedFactorGrid_le_boundedFactorGridWindow b hb_nn (by omega)
    calc Kc (i + 1) * ∑ k ∈ Finset.range (i + 1),
            b (i + 1 - k) * Combinatorics.antidiagonalTupleGrid b (k + 1)
        ≤ Kc (i + 1) * ∑ k ∈ Finset.range (i + 1), w :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (hKc_nn (i + 1))
      _ = (Kc (i + 1) * ((i : ℝ) + 1)) * w := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hAsqrt : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
        (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) ≤
      d * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
      + Real.sqrt ((Kc (i + 1) * ((i : ℝ) + 1)) * w) := by
    have hsplitA : (iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
        (connectionDifferenceSection (I := I) g₁ g₀)).toSection x =
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + (i + 1))
          (iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.raisedKoszul (I := I) g₀ g₁))
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
            g₁)).toSection x +
        (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀) -
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + (i + 1))
            (iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.raisedKoszul (I := I) g₀ g₁))
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.sharpFlatEndoCc (I := I) g₀
              g₁)).toSection x := by
      rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_sub_apply (I := I) (M := M) g₀
        (r := 1) (s := 2 + (i + 1))]
      abel
    rw [hsplitA]
    refine le_trans (DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (2 + (i + 1)) x _ _)
      (add_le_add ?_ (Real.sqrt_le_sqrt hres))
    refine le_trans (sqrt_le_coeff_mul_sqrt (c := d)
      (riemannianFiberNormSq_operatorFieldComposition_sharpFlatEndoCc_contravariantSlot_op_le (I := I) (M := M) g₀ g₁ P htie hδ₀
        hδ_le hδ0 hbound (2 + (i + 1))
        (iteratedCovGrad (I := I) g₀ 1 2 (i + 1)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.raisedKoszul (I := I) g₀ g₁)) x)
          hd) ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrkval) hd
  have hgrad_sqrt : Real.sqrt (riemannianFiberNormSq g₀ 2 (4 + i) x
      ((iteratedCovGrad g₀ 2 4 i
        (connectionDifferenceGradContrInsertionField
          g₀ g₁)).toSection x)) ≤
      Real.sqrt fr * (d * Real.sqrt (riemannianFiberNormSq g₀ 0
          (2 + (i + 2)) x ((iteratedCovGrad g₀ 0 2 (i + 2) P).toSection x))
        + Real.sqrt ((Kc (i + 1) * ((i : ℝ) + 1)) * w)) := by
    have hval : riemannianFiberNormSq g₀ 2 (4 + i) x
        ((iteratedCovGrad g₀ 2 4 i
          (connectionDifferenceGradContrInsertionField
            g₀ g₁)).toSection x) ≤
        (Real.sqrt fr) ^ 2 * riemannianFiberNormSq g₀ 1 (2 + (i + 1)) x
          ((iteratedCovGrad g₀ 1 2 (i + 1)
            (connectionDifferenceSection g₁ g₀)).toSection x) := by
      rw [Real.sq_sqrt hfr]
      exact riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceGradContrInsertionField_le g₀ g₁ i x
    refine le_trans (sqrt_le_coeff_mul_sqrt hval (Real.sqrt_nonneg fr)) ?_
    exact mul_le_mul_of_nonneg_left hAsqrt (Real.sqrt_nonneg fr)
  have hWK_sqrt : Real.sqrt (riemannianFiberNormSq g₀ 2 (4 + i) x
      ((iteratedCovGrad g₀ 2 4 i
        (linearizedRicciConnectionDifferenceOrder0KernelField
        g₀ g₁)).toSection x)) ≤
      6 * Real.sqrt (Qq i * w)
      + 2 * (Real.sqrt fr * (d * Real.sqrt
        (riemannianFiberNormSq g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad g₀ 0 2 (i + 2) P).toSection x))
        + Real.sqrt ((Kc (i + 1) * ((i : ℝ) + 1)) * w))) := by
    exact (sqrt_riemannianFiberNormSq_iteratedCovGrad_orderZeroKernel_le g₀ g₁ i x hquad).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_sqrt (by norm_num)))
  have hcval : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + i) (2 + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
            (I := I) g₀ g₁) i i)
        (iteratedCovGrad (I := I) g₀ 2 4 i
          (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
            (I := I) g₀ g₁))).toSection x) ≤
      (2 * Real.sqrt fr * d) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 4 i
            (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
            (I := I) g₀ g₁)).toSection x) := by
    rw [show (2 * Real.sqrt fr * d) ^ 2 = 4 * fr * d ^ 2 from by
      rw [mul_pow, mul_pow, Real.sq_sqrt hfr]; norm_num]
    exact riemannianFiberNormSq_operatorFieldComposition_ricciCometricFourTraceCastG0_corner_op_le (I := I) (M := M) g₀ g₁ P htie hδ₀
      hδ_le hδ0 hbound i
      (iteratedCovGrad (I := I) g₀ 2 4 i
        (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
        (I := I) g₀ g₁)) x
  have hlow : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + k) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
              (I := I) g₀ g₁) i k)
          (iteratedCovGrad (I := I) g₀ 2 4 k
            (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
              (I := I) g₀ g₁))).toSection x) ≤ Clow i * w := by
    refine le_trans (riemannianFiberNormSq_operatorFieldComposition_argLower_le (I := I) (M := M) g₀ 2 4 2
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0 (I := I)
        g₀ g₁)
      (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
        (I := I) g₀ g₁) i x) ?_
    have hcell : ∀ k ∈ Finset.range i,
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + (i - k)) x
            ((iteratedCovGrad (I := I) g₀ 4 2 (i - k)
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
                (I := I) g₀ g₁)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + k) x
            ((iteratedCovGrad (I := I) g₀ 2 4 k
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
                (I := I) g₀ g₁)).toSection x) ≤
        C4 (i - k) * CK k * Combinatorics.windowPairCellCount (i - k + 1) (k + 3) * w := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h4 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + (i - k)) x
          ((iteratedCovGrad (I := I) g₀ 4 2 (i - k)
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
              (I := I) g₀ g₁)).toSection x) ≤
          C4 (i - k) * Combinatorics.boundedFactorGridWindow b (i + 1) (i - k + 1) :=
        le_trans (hC4 g₁ P htie hδ_le hδ0 hbound (i - k) x)
          (mul_le_mul_of_nonneg_left
            (le_of_eq (sum_antidiagonalTupleGrid_eq_boundedFactorGridWindow b (show (i - k) + 1 ≤ (i + 1) + 1 from by omega)))
            (hC4_nn (i - k)))
      have hKk : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + k) x
          ((iteratedCovGrad (I := I) g₀ 2 4 k
            (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
              (I := I) g₀ g₁)).toSection x) ≤
          CK k * Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3) :=
        le_trans (hCK g₀ g₁ P htie hδ_le hδ0 hbound k x)
          (mul_le_mul_of_nonneg_left
            (le_of_eq (sum_antidiagonalTupleGrid_eq_boundedFactorGridWindow b (show k + 3 ≤ (i + 1) + 1 from by omega)))
            (hCK_nn k))
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + (i - k)) x
              ((iteratedCovGrad (I := I) g₀ 4 2 (i - k)
                (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
                  (I := I) g₀ g₁)).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + k) x
              ((iteratedCovGrad (I := I) g₀ 2 4 k
                (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
                  (I := I) g₀ g₁)).toSection x)
          ≤ (C4 (i - k) * Combinatorics.boundedFactorGridWindow b (i + 1) (i - k + 1)) *
              (CK k * Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3)) :=
            mul_le_mul h4 hKk
              (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (4 + k) x _)
              (mul_nonneg (hC4_nn (i - k))
                (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn (i + 1) (i - k + 1)))
        _ = (C4 (i - k) * CK k) *
              (Combinatorics.boundedFactorGridWindow b (i + 1) (i - k + 1) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3)) := by ring
        _ ≤ (C4 (i - k) * CK k) *
              (Combinatorics.windowPairCellCount (i - k + 1) (k + 3) *
                Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k + 1) + (k + 3) - 1)) :=
            mul_le_mul_of_nonneg_left
              (Combinatorics.boundedFactorGridWindow_mul_le b hb_nn (i + 1) (i - k + 1) (k + 3)
                (by omega) (by omega))
              (mul_nonneg (hC4_nn (i - k)) (hCK_nn k))
        _ = C4 (i - k) * CK k * Combinatorics.windowPairCellCount (i - k + 1) (k + 3) * w := by
            rw [show (i - k + 1) + (k + 3) - 1 = i + 3 from by omega, hw_def]
            ring
    calc (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
            ∑ k ∈ Finset.range i,
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + (i - k)) x
                  ((iteratedCovGrad (I := I) g₀ 4 2 (i - k)
                    (Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
                      (I := I) g₀ g₁)).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + k) x
                  ((iteratedCovGrad (I := I) g₀ 2 4 k
                    (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
                      (I := I) g₀ g₁)).toSection x)
        ≤ (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
            ∑ k ∈ Finset.range i,
              C4 (i - k) * CK k * Combinatorics.windowPairCellCount (i - k + 1) (k + 3) * w :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
            (mul_nonneg (Nat.cast_nonneg i) (diagonalGridGrowthFactor_nonneg (E := E) i))
      _ = Clow i * w := by
          simp only [hClow_def]
          rw [← Finset.sum_mul]
          ring
  have hsplitL0 : (iteratedCovGrad (I := I) g₀ 2 2 i
      (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g₀ g₁)).toSection x =
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
              (I := I) g₀ g₁) i i)
          (iteratedCovGrad (I := I) g₀ 2 4 i
            (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
              (I := I) g₀ g₁))).toSection x +
      (∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + k) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
                (I := I) g₀ g₁) i k)
            (iteratedCovGrad (I := I) g₀ 2 4 k
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
                (I := I) g₀ g₁))).toSection x := by
    rw
      [linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField
      (I := I) (M := M) g₀ g₁,
      iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (I := I) (M := M) g₀ 2 4 2
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
          (I := I) g₀ g₁)
        (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
          (I := I) g₀ g₁) i,
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i)]
  have hself : Real.sqrt fr * Real.sqrt fr = fr := Real.mul_self_sqrt hfr
  have hfold1 : (12 * Real.sqrt fr * d) * Real.sqrt (Qq i * w) =
      Real.sqrt ((144 * fr * d ^ 2 * Qq i) * w) := by
    rw [coeff_mul_sqrt_eq_sqrt_sq_mul (show (0 : ℝ) ≤ 12 * Real.sqrt fr * d from by positivity),
      show (12 * Real.sqrt fr * d) ^ 2 * Qq i = 144 * fr * d ^ 2 * Qq i from by
        rw [mul_pow, mul_pow, Real.sq_sqrt hfr]; ring]
  have hfold2 : (4 * fr * d) * Real.sqrt ((Kc (i + 1) * ((i : ℝ) + 1)) * w) =
      Real.sqrt ((16 * fr ^ 2 * d ^ 2 * (Kc (i + 1) * ((i : ℝ) + 1))) * w) := by
    rw [coeff_mul_sqrt_eq_sqrt_sq_mul (show (0 : ℝ) ≤ 4 * fr * d from by positivity),
      show (4 * fr * d) ^ 2 * (Kc (i + 1) * ((i : ℝ) + 1)) = 16 * fr ^ 2 * d ^ 2 *
        (Kc (i + 1) * ((i : ℝ) + 1)) from by ring]
  have htot : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g₀ g₁)).toSection x)) ≤
      (4 * fr * d ^ 2) * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
      + (Real.sqrt ((144 * fr * d ^ 2 * Qq i) * w) + Real.sqrt
        ((16 * fr ^ 2 * d ^ 2 * (Kc (i + 1) * ((i : ℝ) + 1))) * w) + Real.sqrt ((Clow i) * w)) := by
    rw [hsplitL0]
    refine le_trans (DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
    have hcs : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
              (I := I) g₀ g₁) i i)
          (iteratedCovGrad (I := I) g₀ 2 4 i
            (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
              (I := I) g₀ g₁))).toSection x)) ≤
        (2 * Real.sqrt fr * d) *
          (6 * Real.sqrt (Qq i * w)
            + 2 * (Real.sqrt fr * (d * Real.sqrt
              (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
              + Real.sqrt ((Kc (i + 1) * ((i : ℝ) + 1)) * w)))) :=
      le_trans (sqrt_le_coeff_mul_sqrt hcval (by positivity))
        (mul_le_mul_of_nonneg_left hWK_sqrt (by positivity))
    have hls : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 2 (4 + k) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCastG0
                (I := I) g₀ g₁) i k)
            (iteratedCovGrad (I := I) g₀ 2 4 k
              (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0KernelField
                (I := I) g₀ g₁))).toSection x)) ≤ Real.sqrt (Clow i * w) := Real.sqrt_le_sqrt hlow
    refine le_trans (add_le_add hcs hls) (le_of_eq ?_)
    rw [← hfold1, ← hfold2]
    linear_combination (4 * d ^ 2 * Real.sqrt
      (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
      + 4 * d * Real.sqrt ((Kc (i + 1) * ((i : ℝ) + 1)) * w)) * hself
  have hfin := three_remainder_young_bound
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x _) hw_nn
    (show (0 : ℝ) ≤ 4 * fr * d ^ 2 from by positivity)
    (show (0 : ℝ) ≤ 144 * fr * d ^ 2 * Qq i from by have h1 := hQq_nn i; positivity)
    (show (0 : ℝ) ≤ 16 * fr ^ 2 * d ^ 2 * (Kc (i + 1) * ((i : ℝ) + 1)) from by
      have h1 := hKc_nn (i + 1)
      have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      positivity)
    (show (0 : ℝ) ≤ Clow i from hClow_nn i)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + i) x _) htot
  refine le_trans hfin ?_
  have hcoef : (3 / 2 : ℝ) * (4 * fr * d ^ 2) ^ 2 ≤ ((21 / 4) * fr * d ^ 2) ^ 2 := by
    nlinarith only [sq_nonneg (fr * d ^ 2)]
  have hKeq : Kfun i = 9 *
    (144 * fr * d ^ 2 * Qq i + 16 * fr ^ 2 * d ^ 2 * (Kc (i + 1) * ((i : ℝ) + 1)) + Clow i) := by
    simp only [hKfun_def]
  rw [hKeq]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef hbtop_nn) (le_refl _)

private lemma one_remainder_young_bound {T e btop c K w : ℝ}
    (hbtop : 0 ≤ btop) (hw : 0 ≤ w) (he : 0 ≤ e) (hc : 0 ≤ c) (hK : 0 ≤ K) (hT0 : 0 ≤ T)
    (hT : Real.sqrt T ≤ e * Real.sqrt btop + c * Real.sqrt (K * w)) :
    T ≤ (5 / 4) * e ^ 2 * btop + 5 * c ^ 2 * K * w := by
  set u : ℝ := e * Real.sqrt btop with hu_def
  set v : ℝ := c * Real.sqrt (K * w) with hv_def
  have hu0 : 0 ≤ u := mul_nonneg he (Real.sqrt_nonneg _)
  have hv0 : 0 ≤ v := mul_nonneg hc (Real.sqrt_nonneg _)
  have hTuv : T ≤ (u + v) ^ 2 := by
    have hsq : Real.sqrt T ^ 2 ≤ (u + v) ^ 2 := by
      nlinarith [hT, Real.sqrt_nonneg T]
    rw [Real.sq_sqrt hT0] at hsq
    exact hsq
  have hyoung := DifferentialGeometry.Analysis.add_sq_le_young u v (1 / 4) (by norm_num)
  have hu2 : u ^ 2 = e ^ 2 * btop := by
    rw [hu_def, mul_pow, Real.sq_sqrt hbtop]
  have hv2 : v ^ 2 = c ^ 2 * (K * w) := by
    rw [hv_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hinv : ((1 : ℝ) / 4)⁻¹ = 4 := by norm_num
  rw [hinv] at hyoung
  calc T ≤ (u + v) ^ 2 := hTuv
    _ ≤ (1 + 1 / 4) * u ^ 2 + (1 + 4) * v ^ 2 := hyoung
    _ = (5 / 4) * e ^ 2 * btop + 5 * c ^ 2 * K * w := by
        rw [hu2, hv2]
        ring

theorem decompositionKernelContractionMonomialField_top_order_bounds
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (σ : Equiv.Perm (Fin 4)) (i : ℕ) (x : M),
        (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                (cometricDoublePairTraceCoefficient g₀ g₁) i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6
                  pairTracePermutation
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (domDomCongrSection (I := I) g₀
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                      (iteratedCovGrad (I := I) g₀ 0 2 2
                        (ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x) ≤
          ((1 / (1 - δ₀)) ^ 2) ^ 2 *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
        ∧
        (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                σ)).toSection x
            - (ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                (cometricDoublePairTraceCoefficient g₀ g₁) i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6
                  pairTracePermutation
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (domDomCongrSection (I := I) g₀
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                      (iteratedCovGrad (I := I) g₀ 0 2 2
                        (ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x) ≤
          K i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)) := by
  obtain ⟨K, hK_nn, hres⟩ :=
    decompositionKernelContractionMonomialField_leibniz_remainder_norm_sq_le
      (I := I) (M := M) g₀ hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound σ i x
  exact
    ⟨Analysis.Parabolic.TensorSpectral.riemannianFiberNormSq_secondMetricPairTraceOperator_leibnizDiagonal_ricciContractionRemainder_le
      (I := I) (M := M) g₀ g₁ P htie hδ₀ hδ_le hδ0 hbound σ i x,
    hres g₁ P htie hδ_le hδ0 hbound σ i x⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem decompositionKernelContractionMonomialField_eq_of_finrank_one (h1 : Module.finrank ℝ E = 1)
    (g₀ g₁ : SmoothRiemannianMetric I M) (G : SmoothCcTensor g₀ 0 4)
    (σ σ' : Equiv.Perm (Fin 4)) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
      (I := I) (M := M) g₀ g₁ G σ =
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
        (I := I) (M := M) g₀ g₁ G σ' := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw
    [Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField_toSection
    (I := I) (M := M) g₀ g₁ G σ x,
    Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField_toSection
      (I := I) (M := M) g₀ g₁ G σ' x]
  refine congrArg (fun (T : Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ]
      Tensor0SBundle.Tensor0SSpace 2 I x) =>
    (show TensorRSSpace 2 2 I x from TensorRSSpace.ofCLM T)) ?_
  rw [show
    Analysis.Parabolic.TensorSpectral.curvatureDecompositionMonomialOrthonormalFrameBiContraction
    (I := I) (M := M) g₁
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
        (I := I) (M := M) g₀ G) σ x =
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureDecompositionMonomialFrameContraction
        (I := I) (M := M)
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
          (I := I) (M := M) g₀ G) σ
        (smoothOrthoFrame (I := I) g₁ x) x from rfl,
    show
      Analysis.Parabolic.TensorSpectral.curvatureDecompositionMonomialOrthonormalFrameBiContraction
      (I := I) (M := M) g₁
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
        (I := I) (M := M) g₀ G) σ' x =
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.curvatureDecompositionMonomialFrameContraction
        (I := I) (M := M)
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
          (I := I) (M := M) g₀ G) σ'
        (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective (𝕜 := ℝ)
  apply ContinuousMultilinearMap.ext
  intro v
  rw
    [Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialFibFixedFrame_toModel,
    Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialFibFixedFrame_toModel]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  refine congrArg _ ?_
  have hperm : ∀ (ρ : Equiv.Perm (Fin 4)) (W : Fin 4 → E),
      Tensor0SBundle.Tensor0SSpace.toModel (𝕜 := ℝ)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
            (I := I) (M := M) g₀ G x)
          (fun i => W (ρ i)) =
        Tensor0SBundle.Tensor0SSpace.toModel (𝕜 := ℝ)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
            (I := I) (M := M) g₀ G x) W := by
    intro ρ W
    rw [← ContinuousMultilinearMap.domDomCongr_apply,
      dim1_domDomCongr_eq (E := E) (d := 4) h1
        (show ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ from
          Tensor0SBundle.Tensor0SSpace.toModel (𝕜 := ℝ)
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensorRank4EvalAtUnitZeroSec
              (I := I) (M := M) g₀ G x)) ρ]
  rw [hperm σ, hperm σ']

theorem riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContr_symmSecondCovGrad_topAmplitude_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ}
    (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)).toSection x) ≤
          ((23 / 20 : ℝ) * (Module.finrank ℝ E : ℝ) * (1 / (1 - δ₀)) ^ 2) ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)
            + K i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  by_cases hn1 : Module.finrank ℝ E = 1
  · refine ⟨fun _ => 0, fun _ => le_refl 0, ?_⟩
    intro g₁ P htie δ hδ_le hδ0 hbound i x
    have hzero : DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
        (I := I) (M := M) g₀ g₁
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
        (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 = 0 := by
      rw [show DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
          (I := I) (M := M) g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 =
          (1 / 2 : ℝ) •
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (0 : Fin 4) 2)
              + Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (1 : Fin 4) 3)
              - Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)
              - Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P)) 1) from
                  rfl]
      rw [decompositionKernelContractionMonomialField_eq_of_finrank_one (I := I) (M := M) hn1 g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
            (Equiv.swap (1 : Fin 4) 3) (Equiv.swap (0 : Fin 4) 2),
        decompositionKernelContractionMonomialField_eq_of_finrank_one (I := I) (M := M) hn1 g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) (Equiv.swap (0 : Fin 4) 2),
        decompositionKernelContractionMonomialField_eq_of_finrank_one (I := I) (M := M) hn1 g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P)) 1
            (Equiv.swap (0 : Fin 4) 2)]
      rw [show
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
        (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2)
          + Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2)
          - Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2)
          - Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) = 0 from by abel]
      rw [smul_zero]
    rw [hzero, DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero_section (I := I) g₀ 2 2 i,
      DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_zero_apply (I := I) g₀
        (r := 2) (s := 2 + i) x,
      riemannianFiberNormSq_zero (I := I) (M := M) g₀ 2 (2 + i) x]
    simp only [zero_mul, add_zero]
    exact mul_nonneg (sq_nonneg _)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x _)
  · have hn2 : 2 ≤ Module.finrank ℝ E := by
      have h1 : Module.finrank ℝ E ≠ 0 := NeZero.ne _
      omega
    obtain ⟨KM, hKM_nn, hKM⟩ :=
      decompositionKernelContractionMonomialField_top_order_bounds
      (I := I) (M := M) g₀ hδ₀
    refine ⟨fun i => 5 * 2 ^ 2 * KM i,
      fun i => by have := hKM_nn i; positivity, ?_⟩
    intro g₁ P htie δ hδ_le hδ0 hbound i x
    have hb_nn : ∀ l, (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    have hw_nn : (0 : ℝ) ≤ Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) :=
      Combinatorics.boundedFactorGridWindow_nonneg _ hb_nn (i + 1) (i + 3)
    have hsm : ∀ σ : Equiv.Perm (Fin 4),
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                σ)).toSection x)) ≤
        (1 / (1 - δ₀)) ^ 2 * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0
            (2 + (i + 2)) x ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
          + Real.sqrt (KM i * Combinatorics.boundedFactorGridWindow
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)) := by
      intro σ
      have hconj := hKM g₁ P htie hδ_le hδ0 hbound σ i x
      have h1 := Real.sqrt_le_sqrt hconj.1
      have h2 := Real.sqrt_le_sqrt hconj.2
      have hd2 : Real.sqrt (((1 / (1 - δ₀)) ^ 2) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)) =
          (1 / (1 - δ₀)) ^ 2 *
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)) := by
        rw [Real.sqrt_mul (by positivity) _, Real.sqrt_sq (by positivity)]
      calc Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            (((iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              σ)).toSection x)))
          = Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
              ((((iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              σ)).toSection x)
                - (ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                (cometricDoublePairTraceCoefficient g₀ g₁) i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6
                  pairTracePermutation
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (domDomCongrSection (I := I) g₀
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                      (iteratedCovGrad (I := I) g₀ 0 2 2
                        (ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x)
                + (ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                (cometricDoublePairTraceCoefficient g₀ g₁) i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6
                  pairTracePermutation
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (domDomCongrSection (I := I) g₀
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                      (iteratedCovGrad (I := I) g₀ 0 2 2
                        (ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x)) := by
            rw [sub_add_cancel]
        _ ≤ Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
              (((iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              σ)).toSection x)
                - (ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                (cometricDoublePairTraceCoefficient g₀ g₁) i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6
                  pairTracePermutation
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (domDomCongrSection (I := I) g₀
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                      (iteratedCovGrad (I := I) g₀ 0 2 2
                        (ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x))
            + Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
                ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                (cometricDoublePairTraceCoefficient g₀ g₁) i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6
                  pairTracePermutation
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (domDomCongrSection (I := I) g₀
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                      (iteratedCovGrad (I := I) g₀ 0 2 2
                        (ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x)) :=
            DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _
        _ ≤ Real.sqrt (KM i * Combinatorics.boundedFactorGridWindow
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3))
            + Real.sqrt (((1 / (1 - δ₀)) ^ 2) ^ 2 *
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)) :=
            add_le_add h2 h1
        _ = (1 / (1 - δ₀)) ^ 2 *
              Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
            + Real.sqrt (KM i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)) := by
            rw [hd2]
            ring
    have hsplit : (iteratedCovGrad (I := I) g₀ 2 2 i
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
          (I := I) (M := M) g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)).toSection x =
        (1 / 2 : ℝ) •
          ((iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (0 : Fin 4) 2))).toSection x
          + (iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (1 : Fin 4) 3))).toSection x
          - (iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))).toSection x
          - (iteratedCovGrad (I := I) g₀ 2 2 i
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                1)).toSection x) := by
      rw [show DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
          (I := I) (M := M) g₀ g₁
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 =
          (1 / 2 : ℝ) •
            (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
              (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (0 : Fin 4) 2)
              + Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (1 : Fin 4) 3)
              - Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)
              - Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
                (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P)) 1) from
                  rfl]
      rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul (I := I) (M := M) g₀ 2 2 i]
      rw [iteratedCovGrad_sub (I := I) g₀ 2 2 i, iteratedCovGrad_sub (I := I) g₀ 2 2 i,
        iteratedCovGrad_add (I := I) g₀ 2 2 i]
      rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_smul_apply (I := I) (M := M) g₀
        (r := 2) (s := 2 + i)]
      rw [DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_sub_apply (I := I) (M := M) g₀
          (r := 2) (s := 2 + i),
        DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_sub_apply (I := I) (M := M) g₀
          (r := 2) (s := 2 + i),
        DifferentialGeometry.Analysis.Sobolev.smoothCcTensor_toSection_add_apply (I := I) (M := M) g₀
          (r := 2) (s := 2 + i)]
    have htot : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.decompositionKernelContractionField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)).toSection x)) ≤
        (2 * (1 / (1 - δ₀)) ^ 2) * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 0
            (2 + (i + 2)) x ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x))
          + 2 * Real.sqrt (KM i * Combinatorics.boundedFactorGridWindow
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3)) := by
      rw [hsplit]
      refine le_trans (sqrt_le_coeff_mul_sqrt (c := 1 / 2)
        (le_of_eq (DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2) _))
        (by norm_num)) ?_
      have hsub2 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2))).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (1 : Fin 4) 3))).toSection x
        - (iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))).toSection x)
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              1)).toSection x)
      have hsub1 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2))).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (1 : Fin 4) 3))).toSection x)
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))).toSection x)
      have hadd1 := DifferentialGeometry.TensorMetric.sqrt_riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2))).toSection x)
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (Analysis.Parabolic.TensorSpectral.decompositionKernelContractionMonomialField
            (I := I) (M := M) g₀ g₁
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (1 : Fin 4) 3))).toSection x)
      have h1 := hsm (Equiv.swap (0 : Fin 4) 2)
      have h2 := hsm (Equiv.swap (1 : Fin 4) 3)
      have h3 := hsm (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)
      have h4 := hsm 1
      linarith [hsub2, hsub1, hadd1, h1, h2, h3, h4]
    have hfin := one_remainder_young_bound (hb_nn (i + 2)) hw_nn
      (show (0 : ℝ) ≤ 2 * (1 / (1 - δ₀)) ^ 2 from by positivity)
      (show (0 : ℝ) ≤ (2 : ℝ) from by norm_num) (hKM_nn i)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + i) x _) htot
    refine le_trans hfin (add_le_add ?_ (le_refl _))
    refine mul_le_mul_of_nonneg_right ?_ (hb_nn (i + 2))
    have hfr2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn2
    have hd4 : (0 : ℝ) ≤ ((1 / (1 - δ₀)) ^ 2) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul hfr2 hfr2 (by norm_num) (by linarith)) hd4]

end DifferentialGeometry.Analysis.Spectral

end
