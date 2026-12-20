/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.GridIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient.PerOrderJetTower
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ConvexPerturbationC2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import Mathlib.Analysis.MeanInequalities

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (metricPerturbationPath_bounds iteratedCovGrad_convexPerturbation_norm_sq_le)

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (ricciOrderZeroRiemannCoeff raisedKoszul)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section L2OutputBounds

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain metricPerturbationPathDomain)

theorem inverseMetricDifferenceSlotCoefficient_perOrder_l2_tame
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R₀) →
        ∀ (i : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 2 2 i (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2) := by
  obtain ⟨Cgrid, hCgrid_nn, hgrid⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_inverseMetricDifferenceSlotCoefficient_diagonalProductGrid_le (I := I) (M := M)
      g₀ hδ₀
  obtain ⟨K, hK, h⟩ :=
    DifferentialGeometry.Integral.Connection.grid_integral_tame g₀ 0 2 (a + 2) (by omega) hR₀
  refine ⟨fun i => Cgrid i * K i, fun i => mul_nonneg (hCgrid_nn i) (hK i),
    fun g₁ P δ hδ_le hδ htie hPball i => ?_⟩
  obtain ⟨hint, hbound⟩ := h P hPball i
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs g₀ 2 (2 + i)
    (iteratedCovGrad g₀ 2 2 i (inverseMetricDifferenceSlotCoefficient g₀ g₁))
    _ (hint.const_mul (Cgrid i)) (fun x => hgrid g₁ P htie hδ_le (hδ.nonneg x) hδ i x)
  refine key.trans ?_
  rw [MeasureTheory.integral_const_mul, mul_assoc (Cgrid i)]
  exact mul_le_mul_of_nonneg_left hbound (hCgrid_nn i)

theorem inverseMetricDifferenceSlotCoefficient_perOrder_l2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖iteratedCovGrad (I := I) g₀ 2 2 i (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤ K i := by
  obtain ⟨K, hK, h⟩ := inverseMetricDifferenceSlotCoefficient_perOrder_l2_tame g₀ a ha_super hR hδ₀
  refine ⟨fun i => K i * (1 + R ^ 2), fun i => mul_nonneg (hK i) (by positivity),
    fun g₁ P δ hδ_le hδ htie hP i hi => ?_⟩
  exact (h g₁ P hδ_le hδ htie hP i).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hP i (by omega)) 2)) (hK i))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
/-- Restrict a uniform metric coefficient estimate to the convex perturbation path. -/
theorem metricCoefficient_path_l2_of_ballUniform
    (g : SmoothRiemannianMetric I M) {r t : ℕ} (F : SmoothRiemannianMetric I M → SmoothCcTensor g r t)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {a : ℕ} {R : ℝ}
    (hF : ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ ≤ δ₀ →
        metricCauchySchwarzBound g (ccTensorBilinSymm g P) δ →
        (∀ y v w, g₁.inner y v w = g.inner y v w + ccTensorBilinSymm g P y v w) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g 0 2 j P‖ ≤ R) →
        ∀ i : ℕ, i ≤ a → ‖iteratedCovGrad g r t i (F g₁)‖ ^ 2 ≤ K i) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g 0 2)
        {δ : ℝ} (_ : δ ≤ δ₀) (hδ : metricCauchySchwarzBound g (ccTensorBilinSymm g T) δ)
        {δ' : ℝ} (_ : δ' ≤ δ₀) (hδ' : metricCauchySchwarzBound g (ccTensorBilinSymm g T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g 0 2 j T'‖ ≤ R) →
        ∀ i : ℕ, i ≤ a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad g r t i (F (metricPerturbationPath g T T' hδ hδ' s))‖ ^ 2 ≤ K i := by
  obtain ⟨K, hK, h⟩ := hF
  refine ⟨K, hK, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hT hT' i hi s hs
  obtain ⟨htie, hδP_le, hδP, hP⟩ :=
    metricPerturbationPath_bounds hδ₀ hδ_le hδ'_le hδ hδ' hT hT' hs
  exact h _ _ hδP_le hδP htie hP i hi

/-- Transfer the inverse metric estimate to a tensor coefficient of any rank.
A bound for the variation at a single order is enough. -/
theorem metricCoefficient_perOrder_l2_tame
    (g : SmoothRiemannianMetric I M) {r t : ℕ} (F : SmoothRiemannianMetric I M → SmoothCcTensor g r t)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq g r (t + i) x ((iteratedCovGrad g r t i
        (F g₁ - F g)).toSection x) ≤ C * riemannianFiberNormSq g 2 (2 + i) x
        ((iteratedCovGrad g 2 2 i (inverseMetricDifferenceSlotCoefficient g g₁)).toSection x))
    (a : ℕ) (ha : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ ≤ δ₀ →
        metricCauchySchwarzBound g (ccTensorBilinSymm g P) δ →
        (∀ y v w, g₁.inner y v w = g.inner y v w + ccTensorBilinSymm g P y v w) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g 0 2 j P‖ ≤ R) →
        ∀ i : ℕ, ‖iteratedCovGrad g r t i (F g₁)‖ ^ 2 ≤
          K i * (1 + ‖iteratedCovGrad g 0 2 i P‖ ^ 2) := by
  obtain ⟨B, hB, hb⟩ := inverseMetricDifferenceSlotCoefficient_perOrder_l2_tame g a ha hR hδ₀
  refine ⟨fun i => 2 * ‖iteratedCovGrad g r t i (F g)‖ ^ 2 + 2 * (C * B i),
    fun i => by have := hB i; positivity, ?_⟩
  intro g₁ P δ hδ_le hδ htie hP i
  have h := norm_sq_le_of_riemannianFiberNormSq_le g _ _ (hF g₁ i)
  have hd := h.trans (mul_le_mul_of_nonneg_left (hb g₁ P hδ_le hδ htie hP i) hC)
  rw [← mul_assoc] at hd
  have hx := norm_add_sq_le_norm_sq_add_norm_sq (iteratedCovGrad g r t i (F g))
    (iteratedCovGrad g r t i (F g₁ - F g))
  rw [← iteratedCovGrad_add, add_sub_cancel] at hx
  rw [add_mul, mul_assoc 2 (C * B i)]
  exact hx.trans (add_le_add (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (sq_nonneg _))) (mul_le_mul_of_nonneg_left hd (by norm_num)))

/-- Uniform application of the same estimate along a path of metrics. -/
theorem metricCoefficient_path_l2_ballUniform
    (g : SmoothRiemannianMetric I M) {r t : ℕ} (F : SmoothRiemannianMetric I M → SmoothCcTensor g r t)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq g r (t + i) x ((iteratedCovGrad g r t i
        (F g₁ - F g)).toSection x) ≤ C * riemannianFiberNormSq g 2 (2 + i) x
        ((iteratedCovGrad g 2 2 i (inverseMetricDifferenceSlotCoefficient g g₁)).toSection x))
    (a : ℕ) (ha : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g 0 2)
        {δ : ℝ} (_ : δ ≤ δ₀) (hδ : metricCauchySchwarzBound g (ccTensorBilinSymm g T) δ)
        {δ' : ℝ} (_ : δ' ≤ δ₀) (hδ' : metricCauchySchwarzBound g (ccTensorBilinSymm g T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g 0 2 j T'‖ ≤ R) →
        ∀ i : ℕ, i ≤ a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad g r t i (F (metricPerturbationPath g T T' hδ hδ' s))‖ ^ 2 ≤ K i := by
  apply metricCoefficient_path_l2_of_ballUniform g F hδ₀
  obtain ⟨K, hK, h⟩ := metricCoefficient_perOrder_l2_tame g F hC hF a ha hR hδ₀
  refine ⟨fun i => K i * (1 + R ^ 2), fun i => mul_nonneg (hK i) (by positivity), ?_⟩
  intro g₁ P δ hδ_le hδ htie hP i hi
  refine (h _ _ hδ_le hδ htie hP i).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) (hP i (by omega)) 2)) (hK i)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciFirstOrderKoszulCoeff_eq_raisedKoszul_contract_cometricDoubleTraceCastG0
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciFirstOrderKoszulCoeff
        (I := I) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 2 (raisedKoszul (I := I) g₀ g₁)
        (pureTrace g₀ g₁ 1) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciFirstOrderKoszulCoeff_eq_ccOperatorFieldComp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciFirstOrderKoszulCoeff
        (I := I) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 2 (raisedKoszul (I := I) g₀ g₁)
        (pureTrace g₀ g₁ 1) :=
  ricciFirstOrderKoszulCoeff_eq_raisedKoszul_contract_cometricDoubleTraceCastG0
    (I := I) (M := M) g₀ g₁

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral in
/-- The lowered and raised Koszul tensors have the same norm. A single
Sobolev estimate controls both pointwise orders used in products. -/
theorem raisedKoszul_jet_bounds
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j P‖ ≤ R) →
        (∀ n : ℕ, n ≤ 1 → ∀ x : M, riemannianFiberNormSq g₀ 1 (2 + n) x
            ((iteratedCovGrad g₀ 1 2 n (raisedKoszul g₀ g₁)).toSection x) ≤ Λ ^ 2) ∧
        ∀ i : ℕ, i ≤ a + 1 →
          ∑ n ∈ Finset.range (i + 1),
              ‖iteratedCovGrad g₀ 1 2 n (raisedKoszul g₀ g₁)‖ ^ 2 ≤ F i := by
  obtain ⟨D, hD, h⟩ :=
    exists_fiberNormSq_iteratedCovGrad_le_of_l2_bounds g₀ 0 2 2 (a + 2) (by omega)
  refine ⟨D * R, fun i => ((i + 1 : ℕ) : ℝ) * R ^ 2, mul_nonneg hD hR,
    fun i => by positivity, fun g₁ P htie hP => ⟨?_, ?_⟩⟩
  · exact fun n hn x => (riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le g₀ g₁ P htie n x).trans
      (h P hR hP (n + 1) (by omega) x)
  · intro i hi
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range (i + 1)) fun n hn =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_iteratedCovGrad_raisedKoszul_le g₀ g₁ P htie n).trans
          (hP (n + 1) (by have := Finset.mem_range.mp hn; omega))) 2

theorem pureTrace_order0sup_jetL2_ballUniform (p : ℕ)
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq g₀ (p + 2) p x
            ((pureTrace g₀ g₁ p).toSection x) ≤ Λ ^ 2) ∧
        ∀ (i : ℕ), i ≤ a →
          ∑ l ∈ Finset.range (i + 1),
              ‖iteratedCovGrad g₀ (p + 2) p l (pureTrace g₀ g₁ p)‖ ^ 2 ≤ F i := by
  obtain ⟨C, hC, hc⟩ := invDiff_grid_uniform (I := I) (M := M) hδ₀
  let D := (Module.finrank ℝ E : ℝ) ^ (p + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨K, hK, h⟩ := metricCoefficient_perOrder_l2_tame g₀ (fun g₁ => pureTrace g₀ g₁ p) hD
    (fun g₁ => riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g₀ g₁ p) a ha_super hR hδ₀
  refine ⟨Real.sqrt (2 * D + 2 * (D * C 0)),
    fun i => ∑ j ∈ Finset.range (i + 1), K j * (1 + R ^ 2), Real.sqrt_nonneg _,
    fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hK j) (by positivity), ?_⟩
  intro g₁ P δ hδ_le hδ htie hP
  constructor
  · intro x
    have hinv := hc g₀ g₁ P htie hδ_le (hδ.nonneg x) hδ 0 x
    have hpt := riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g₀ g₁ p 0 x
    have h0 := riemannianFiberNormSq_iteratedCovGrad_pureTrace_self g₀ p 0 x
    simp only [ite_true, Nat.add_zero, iteratedCovGrad_zero] at hpt h0
    have hs := riemannianFiberNormSq_add_le g₀ (p + 2) p x
      ((pureTrace g₀ g₀ p).toSection x) ((pureTrace g₀ g₁ p - pureTrace g₀ g₀ p).toSection x)
    rw [← Pi.add_apply, ← ContMDiffSection.coe_add, ← SmoothCcTensor.toSection_add,
      add_sub_cancel, h0] at hs
    rw [Real.sq_sqrt (by have := hC 0; positivity)]
    refine hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpt.trans ?_) (by norm_num)))
    exact mul_le_mul_of_nonneg_left (by simpa using hinv) hD
  · intro i hi
    refine Finset.sum_le_sum fun j hj => (h g₁ P hδ_le hδ htie hP j).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
      (hP j (by have := Finset.mem_range.mp hj; omega)) 2)) (hK j)

theorem ricciFirstOrderKoszulCoeff_perOrder_l2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciFirstOrderKoszulCoeff
              (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤ K i := by
  obtain ⟨ΛA, FΦ, hΛA, hFΦ_nn, hΦfeed⟩ :=
    raisedKoszul_jet_bounds g₀ a ha_super hR
  obtain ⟨ΛB, FW, hΛB, hFW_nn, hWfeed⟩ :=
    pureTrace_order0sup_jetL2_ballUniform 1
      (I := I) (M := M) (E := E) g₀ a ha_super hR hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 3 2 1 i).choose * (ΛB ^ 2 * FΦ i + ΛA ^ 2 * FW i),
    fun i => by
      refine mul_nonneg (mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) i)
        (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
          (I := I) (M := M) g₀ 1 3 2 1 i).choose_spec.1) (add_nonneg ?_ ?_)
      · exact mul_nonneg (sq_nonneg _) (hFΦ_nn i)
      · exact mul_nonneg (sq_nonneg _) (hFW_nn i), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  obtain ⟨hΦlow, hΦsum⟩ := hΦfeed g₁ P htie hPball
  have hΦsup := hΦlow 0 (Nat.zero_le _)
  simp only [iteratedCovGrad_zero, Nat.add_zero] at hΦsup
  obtain ⟨hWsup, hWsum⟩ := hWfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hgrid_int, hgrid_bound⟩ :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 2 1 i).choose_spec.2
      (raisedKoszul (I := I) g₀ g₁) (pureTrace g₀ g₁ 1) ΛA ΛB hΛA hΛB hΦsup
        hWsup
  rw [ricciFirstOrderKoszulCoeff_eq_raisedKoszul_contract_cometricDoubleTraceCastG0 (I := I) (M := M)
    g₀ g₁]
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (2 + i)
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (ccOperatorFieldComp (I := I) (M := M) g₀ 3 1 2 (raisedKoszul (I := I) g₀ g₁)
        (pureTrace g₀ g₁ 1)))
    (fun x => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 3 1 l
                  (pureTrace g₀ g₁ 1)).toSection x))
    (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) i))
    (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
      (I := I) (M := M) g₀
      i 3 1 2 (raisedKoszul (I := I) g₀ g₁) (pureTrace g₀ g₁ 1) x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  have hAnn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := diagonalGridGrowthFactor_nonneg (E := E) i
  have hCnn : (0 : ℝ) ≤ (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 2 1 i).choose :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 1 3 2 1 i).choose_spec.1
  calc diagonalGridGrowthFactor (E := E) i * ∫ x,
          (∑ n ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                ((iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (i + 1 - n),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                    ((iteratedCovGrad (I := I) g₀ 3 1 l
                      (pureTrace g₀ g₁ 1)).toSection x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 1 3 2 1 i).choose *
            (ΛB ^ 2 * ∑ n ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2
              + ΛA ^ 2 * ∑ l ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 3 1 l (pureTrace g₀ g₁ 1)‖ ^
                  2)) :=
        mul_le_mul_of_nonneg_left hgrid_bound hAnn
    _ ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 1 3 2 1 i).choose * (ΛB ^ 2 * FΦ i + ΛA ^ 2 * FW i)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCnn) hAnn
        have h1 := mul_le_mul_of_nonneg_left (hΦsum i (by omega)) (sq_nonneg ΛB)
        have h2 := mul_le_mul_of_nonneg_left (hWsum i hi) (sq_nonneg ΛA)
        linarith
    _ = diagonalGridGrowthFactor (E := E) i *
          (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 1 3 2 1 i).choose * (ΛB ^ 2 * FΦ i + ΛA ^ 2 * FW i) := by
        ring

end L2OutputBounds

end DifferentialGeometry.Analysis.Sobolev

end
