/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.BoundedFactorProductGrid
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (gFibreOpBound ccTensorBilinSymm ccTensorBilin ccTensorBilin_apply ccTensorModel
    ccTensorMultilinear ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace CurvatureCoefficientDifferenceJetTower
end CurvatureCoefficientDifferenceJetTower

open CurvatureCoefficientDifferenceJetTower

section TopOrderSeparatedResidualIntegrator

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem productTerm_integral_tame_le_ordS
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (u : SmoothCcTensor g₀ 0 s)
    {R : ℝ} (hR : 0 ≤ R)
    (i : ℕ) (hi1 : 1 ≤ i)
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ)
    (hΛsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (u.toSection x) ≤ Λ ^ 2)
    (hNi : ‖iteratedCovGrad (I := I) g₀ 0 s i u‖ ≤ R)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hGNP : ∀ j : ℕ, 0 < j → j < i →
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + j) x
              ((iteratedCovGrad (I := I) g₀ 0 s j u).toSection x)) ^ ((i : ℝ) / (j : ℝ))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i : ℝ)) ≤
        C * Λ ^ (2 * (1 - (j : ℝ) / (i : ℝ))) * R ^ (2 * (j : ℝ) / (i : ℝ)))
    (n : ℕ) (hn_le : n ≤ i) (e : Fin n → ℕ) (he : ∑ m, e m = i) :
    MeasureTheory.Integrable
        (fun x => ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 s (e m) u).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 s (e m) u).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (i : ℝ) * (max Λ (max C 1)) ^ (7 * i) * R ^ 2 := by
  exact DifferentialGeometry.Integral.Connection.grid_prod_int_le g₀ u hR i hi1 hΛ_nn hΛsup hNi
    hC_nn hGNP n hn_le e he

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem cappedTopLayerCell_integral_le
    (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    {Lam : ℝ} (hLam_nn : 0 ≤ Lam)
    (hΛsup_low : ∀ (m : ℕ), m ≤ 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) ≤ Lam ^ 2)
    (Cgn : ℕ → ℝ) (hCgn_nn : ∀ k, 0 ≤ Cgn k)
    (hGNv : ∀ (i₀ : ℕ), 1 ≤ i₀ → ∀ (j : ℕ), 0 < j → j < i₀ →
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + j) x
              ((iteratedCovGrad (I := I) g₀ 0 (2 + 2) j
                (iteratedCovGrad (I := I) g₀ 0 2 2 P)).toSection x)) ^ ((i₀ : ℝ) / (j : ℝ))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i₀ : ℝ)) ≤
        Cgn i₀ * Lam ^ (2 * (1 - (j : ℝ) / (i₀ : ℝ))) *
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
            (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ (2 * (j : ℝ) / (i₀ : ℝ)))
    (i n : ℕ) (e : Fin n → ℕ) (hn : n ≤ i + 2)
    (he_sum : ∑ m, e m = i + 2) (he_cap : ∀ m, e m ≤ i + 1)
    (MBv : ℝ) (hMBv1 : 1 ≤ MBv) (hMBv_Lam : Lam ≤ MBv)
    (hMBv_vol : ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal ≤ MBv)
    (hMBv_Cgn : ∀ k, k ≤ i → Cgn k ≤ MBv) :
    (∫ x, ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      (((i : ℝ) + 2) * MBv ^ (9 * (i + 2))) *
        (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hMBv_nn : 0 ≤ MBv := le_trans zero_le_one hMBv1
  have hLam2_nn : 0 ≤ Lam ^ 2 := sq_nonneg _
  set Wsum : ℝ := 1 + ∑ j ∈ Finset.range (i + 2),
    ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 with hWsum
  have hWsum1 : 1 ≤ Wsum := by
    rw [hWsum]
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (i + 2)) =>
      sq_nonneg (‖iteratedCovGrad (I := I) g₀ 0 2 j P‖))
    linarith
  have hWsum_nn : 0 ≤ Wsum := le_trans zero_le_one hWsum1
  set F : M → ℝ := fun x => ∏ m : Fin n,
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) with hF
  have hfac_nn : ∀ (m : Fin n) (x : M),
      0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) :=
    fun m x => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m) x _
  have hfac_cont : ∀ m : Fin n, Continuous (fun x =>
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
    intro m
    have hc := Integral.L2.SmoothCcTensor.continuous_inner_self (I := I) (M := M)
      (iteratedCovGrad (I := I) g₀ 0 2 (e m) P)
    refine hc.congr (fun x => ?_)
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x),
      ← Integral.L2.SmoothCcTensor.toFun_apply (I := I) (M := M)
        (iteratedCovGrad (I := I) g₀ 0 2 (e m) P) x]
  have hF_int : MeasureTheory.Integrable F μ := by
    have hcp : Continuous F := by
      rw [hF]; exact continuous_finsetProd _ (fun m _ => hfac_cont m)
    exact hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set high : Finset (Fin n) := Finset.univ.filter (fun m => 3 ≤ e m) with hhigh
  set low : Finset (Fin n) := Finset.univ.filter (fun m => ¬ 3 ≤ e m) with hlow
  have hmem_high : ∀ m : Fin n, m ∈ high ↔ 3 ≤ e m := fun m => by
    rw [hhigh, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ m, h⟩⟩
  have hmem_low : ∀ m : Fin n, m ∈ low ↔ ¬ 3 ≤ e m := fun m => by
    rw [hlow, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ m, h⟩⟩
  have hlowbnd : ∀ (x : M),
      (∏ m ∈ low, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤ Lam ^ (2 * low.card) := by
    intro x
    calc (∏ m ∈ low, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
        ≤ ∏ _m ∈ low, Lam ^ 2 := by
          apply Finset.prod_le_prod₀ (fun m _ => hfac_nn m x)
          intro m hm
          have hem : e m ≤ 2 := by
            have := (hmem_low m).mp hm; omega
          exact hΛsup_low (e m) hem x
      _ = Lam ^ (2 * low.card) := by rw [Finset.prod_const, ← pow_mul, Nat.mul_comm]
  by_cases hne : high.Nonempty
  · have hcard_pos : 0 < high.card := Finset.Nonempty.card_pos hne
    set i₀ : ℕ := ∑ m ∈ high, (e m - 2) with hi₀
    have hge3 : ∀ m ∈ high, 3 ≤ e m := fun m hm => (hmem_high m).mp hm
    have hn'_le : high.card ≤ i₀ := by
      rw [hi₀, Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro m hm; have := hge3 m hm; omega
    have hi₀_ge1 : 1 ≤ i₀ := le_trans hcard_pos hn'_le
    have heq_sum : (∑ m ∈ high, e m) = i₀ + 2 * high.card := by
      have h1 : (∑ m ∈ high, e m) = ∑ m ∈ high, ((e m - 2) + 2) :=
        Finset.sum_congr rfl (fun m hm => by have := hge3 m hm; omega)
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← hi₀,
        Nat.mul_comm]
    have hsum_high_le : (∑ m ∈ high, e m) ≤ i + 2 := by
      calc (∑ m ∈ high, e m) ≤ ∑ m : Fin n, e m :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = i + 2 := he_sum
    have hi₀_bound : 2 + i₀ ≤ i + 1 := by
      rcases Nat.lt_or_ge high.card 2 with h1 | h2
      · have hcard1 : high.card = 1 := by omega
        obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hcard1
        have hsingle : (∑ m ∈ high, e m) = e m₀ := by rw [hm₀, Finset.sum_singleton]
        have hcap0 : e m₀ ≤ i + 1 := he_cap m₀
        omega
      · omega
    set ι : Fin high.card → {m // m ∈ high} := fun m' => (Finset.equivFin high).symm m' with hι
    set e' : Fin high.card → ℕ := fun m' => e ((ι m' : Fin n)) - 2 with he'
    have hge3' : ∀ m' : Fin high.card, 3 ≤ e ((ι m' : Fin n)) :=
      fun m' => hge3 _ (ι m').2
    have he'_sum : (∑ m', e' m') = i₀ := by
      rw [hi₀, ← Finset.sum_coe_sort high (fun m => e m - 2)]
      exact Equiv.sum_comp (Finset.equivFin high).symm (fun m : {m // m ∈ high} => e ↑m - 2)
    have hcongr_local : ∀ (x : M) (n₁ n₂ : ℕ), n₁ = n₂ →
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n₁) x
          ((iteratedCovGrad (I := I) g₀ 0 2 n₁ P).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n₂) x
          ((iteratedCovGrad (I := I) g₀ 0 2 n₂ P).toSection x) := by
      intro x n₁ n₂ h; subst h; rfl
    have hcellprod : ∀ x : M,
        (∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
        ∏ m' : Fin high.card,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + e' m') x
            ((iteratedCovGrad (I := I) g₀ 0 (2 + 2) (e' m')
              (iteratedCovGrad (I := I) g₀ 0 2 2 P)).toSection x) := by
      intro x
      rw [← Finset.prod_coe_sort high (fun m =>
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)),
        ← Equiv.prod_comp (Finset.equivFin high).symm
          (fun m : {m // m ∈ high} =>
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e ↑m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e ↑m) P).toSection x))]
      refine Finset.prod_congr rfl (fun m' _ => ?_)
      symm
      rw [riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 2 (e' m') P x]
      exact hcongr_local x (2 + e' m') (e ((ι m' : Fin n))) (by
        have := hge3' m'; simp only [he']; omega)
    have hΛsup_v2 : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 2) x
          ((iteratedCovGrad (I := I) g₀ 0 2 2 P).toSection x) ≤ Lam ^ 2 :=
      hΛsup_low 2 (le_refl 2)
    have htmpl := productTerm_integral_tame_le_ordS (I := I) (M := M) g₀ (2 + 2)
      (iteratedCovGrad (I := I) g₀ 0 2 2 P)
      (norm_nonneg (iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
        (iteratedCovGrad (I := I) g₀ 0 2 2 P)))
      i₀ hi₀_ge1 hLam_nn hΛsup_v2 (le_refl _) (hCgn_nn i₀) (hGNv i₀ hi₀_ge1)
      high.card hn'_le e' he'_sum
    have hhigh_int : MeasureTheory.Integrable
        (fun x => ∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) μ := by
      have hcp : Continuous (fun x => ∏ m ∈ high,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) :=
        continuous_finsetProd _ (fun m _ => hfac_cont m)
      exact hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnorm_int : ∀ (s' : ℕ) (w : Integral.L2.SmoothCcTensor g₀ 0 s'),
        (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 s' x (w.toSection x) ∂μ) = ‖w‖ ^ 2 := by
      intro s' w
      rw [SmoothCcTensor.norm_def w, hμ]
      exact (tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀ 0 s'
        (w.toSection)).symm
    have hhigh_le : (∫ x, ∏ m ∈ high,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) ∂μ) ≤
        (i₀ : ℝ) * (max Lam (max (Cgn i₀) 1)) ^ (7 * i₀) *
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
            (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2 := by
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hcellprod)]
      exact htmpl.2
    have hRsq_le : ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
        (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2 ≤ Wsum := by
      have e1 : ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
          (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2 =
          ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i₀) x
            ((iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
              (iteratedCovGrad (I := I) g₀ 0 2 2 P)).toSection x) ∂μ :=
        (hnorm_int ((2 + 2) + i₀) (iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
          (iteratedCovGrad (I := I) g₀ 0 2 2 P))).symm
      have e2 : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i₀) x
            ((iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
              (iteratedCovGrad (I := I) g₀ 0 2 2 P)).toSection x) ∂μ) =
          ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + i₀)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (2 + i₀) P).toSection x) ∂μ := by
        apply MeasureTheory.integral_congr_ae
        refine Filter.Eventually.of_forall (fun x => ?_)
        exact riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 2 i₀ P x
      have e3 : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + i₀)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (2 + i₀) P).toSection x) ∂μ) =
          ‖iteratedCovGrad (I := I) g₀ 0 2 (2 + i₀) P‖ ^ 2 :=
        hnorm_int (2 + (2 + i₀)) (iteratedCovGrad (I := I) g₀ 0 2 (2 + i₀) P)
      have hmem : 2 + i₀ ∈ Finset.range (i + 2) := Finset.mem_range.mpr (by omega)
      have hle_sum : ‖iteratedCovGrad (I := I) g₀ 0 2 (2 + i₀) P‖ ^ 2 ≤
          ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun j => ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
          (fun j _ => sq_nonneg _) hmem
      rw [e1, e2, e3, hWsum]; linarith
    have hRsq_nn : 0 ≤ ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
        (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2 := sq_nonneg _
    have hmax_nn : 0 ≤ max Lam (max (Cgn i₀) 1) :=
      le_trans hLam_nn (le_max_left _ _)
    have hmax1 : (1 : ℝ) ≤ max Lam (max (Cgn i₀) 1) :=
      le_trans (le_max_right (Cgn i₀) 1) (le_max_right Lam _)
    have hmax_le : max Lam (max (Cgn i₀) 1) ≤ MBv := by
      apply max_le hMBv_Lam
      apply max_le (hMBv_Cgn i₀ (by omega)) hMBv1
    have hlowcard_le : low.card ≤ i + 2 :=
      le_trans (Finset.card_filter_le _ _) (le_trans (by simp) hn)
    have hLampow_nn : 0 ≤ Lam ^ (2 * low.card) := pow_nonneg hLam_nn _
    have hsplit : ∀ x : M, F x =
        (∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) *
        (∏ m ∈ low, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      intro x
      rw [hF, hhigh, hlow]
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m => 3 ≤ e m)
        (fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))).symm
    have hFbnd : ∀ x : M, F x ≤ Lam ^ (2 * low.card) *
        (∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      intro x
      rw [hsplit x]
      have hhnn : 0 ≤ ∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) :=
        Finset.prod_nonneg (fun m _ => hfac_nn m x)
      calc (∏ m ∈ high, _) * (∏ m ∈ low, _)
          ≤ (∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) * Lam ^ (2 * low.card) :=
            mul_le_mul_of_nonneg_left (hlowbnd x) hhnn
        _ = Lam ^ (2 * low.card) * (∏ m ∈ high, _) := by ring
    have hfinal : (∫ x, F x ∂μ) ≤ Lam ^ (2 * low.card) *
        ((i₀ : ℝ) * (max Lam (max (Cgn i₀) 1)) ^ (7 * i₀) *
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
            (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2) := by
      calc (∫ x, F x ∂μ)
          ≤ ∫ x, Lam ^ (2 * low.card) *
              (∏ m ∈ high, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ∂μ :=
            MeasureTheory.integral_mono hF_int (hhigh_int.const_mul _) hFbnd
        _ = Lam ^ (2 * low.card) * ∫ x, ∏ m ∈ high,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) ∂μ :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ Lam ^ (2 * low.card) *
              ((i₀ : ℝ) * (max Lam (max (Cgn i₀) 1)) ^ (7 * i₀) *
                ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
                  (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hhigh_le hLampow_nn
    refine le_trans hfinal ?_
    have hLL : Lam ^ (2 * low.card) ≤ MBv ^ (2 * (i + 2)) :=
      le_trans (pow_le_pow_left₀ hLam_nn hMBv_Lam _)
        (pow_le_pow_right₀ hMBv1 (by omega))
    have hMM : (max Lam (max (Cgn i₀) 1)) ^ (7 * i₀) ≤ MBv ^ (7 * (i + 2)) :=
      le_trans (pow_le_pow_left₀ hmax_nn hmax_le _)
        (pow_le_pow_right₀ hMBv1 (by omega))
    have hi₀R : (i₀ : ℝ) ≤ (i : ℝ) + 2 := by
      have : i₀ ≤ i + 2 := by omega
      exact_mod_cast le_trans this (by norm_num)
    have hpowsum : MBv ^ (2 * (i + 2)) * MBv ^ (7 * (i + 2)) = MBv ^ (9 * (i + 2)) := by
      rw [← pow_add]; congr 1; ring
    calc Lam ^ (2 * low.card) *
          ((i₀ : ℝ) * (max Lam (max (Cgn i₀) 1)) ^ (7 * i₀) *
            ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
              (iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ 2)
        ≤ MBv ^ (2 * (i + 2)) *
            (((i : ℝ) + 2) * MBv ^ (7 * (i + 2)) * Wsum) := by
          apply mul_le_mul hLL _ (by positivity) (by positivity)
          apply mul_le_mul (mul_le_mul hi₀R hMM (by positivity) (by positivity)) hRsq_le
            hRsq_nn (by positivity)
      _ = ((i : ℝ) + 2) * (MBv ^ (2 * (i + 2)) * MBv ^ (7 * (i + 2))) * Wsum := by ring
      _ = ((i : ℝ) + 2) * MBv ^ (9 * (i + 2)) * Wsum := by rw [hpowsum]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hallow : ∀ m : Fin n, e m ≤ 2 := by
      intro m
      by_contra h
      have hm3 : 3 ≤ e m := by omega
      have hmem : m ∈ high := (hmem_high m).mpr hm3
      rw [hne] at hmem
      exact absurd hmem (by simp)
    have hFbnd : ∀ x : M, F x ≤ Lam ^ (2 * n) := by
      intro x
      rw [hF]
      calc (∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
          ≤ ∏ _m : Fin n, Lam ^ 2 := by
            apply Finset.prod_le_prod₀ (fun m _ => hfac_nn m x)
            intro m _; exact hΛsup_low (e m) (hallow m) x
        _ = Lam ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, Nat.mul_comm]
    have hvol_int : (∫ x, F x ∂μ) ≤ Lam ^ (2 * n) *
        ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal := by
      calc (∫ x, F x ∂μ)
          ≤ ∫ _x, Lam ^ (2 * n) ∂μ :=
            MeasureTheory.integral_mono hF_int (MeasureTheory.integrable_const _) hFbnd
        _ = Lam ^ (2 * n) * ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hμ,
              MeasureTheory.measureReal_def, mul_comm]
    refine le_trans hvol_int ?_
    have hLampow_nn : 0 ≤ Lam ^ (2 * n) := pow_nonneg hLam_nn _
    have hLn : Lam ^ (2 * n) ≤ MBv ^ (2 * (i + 2)) :=
      le_trans (pow_le_pow_left₀ hLam_nn hMBv_Lam _)
        (pow_le_pow_right₀ hMBv1 (by omega))
    have hbase : Lam ^ (2 * n) *
        ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal ≤
        MBv ^ (2 * (i + 2)) * MBv := by
      apply mul_le_mul hLn hMBv_vol ENNReal.toReal_nonneg (pow_nonneg hMBv_nn _)
    have hpow_le : MBv ^ (2 * (i + 2)) * MBv ≤ MBv ^ (9 * (i + 2)) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hMBv1 (by omega)
    have hfinal2 : Lam ^ (2 * n) *
        ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal ≤
        MBv ^ (9 * (i + 2)) := le_trans hbase hpow_le
    calc Lam ^ (2 * n) *
          ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal
        ≤ MBv ^ (9 * (i + 2)) := hfinal2
      _ = 1 * (MBv ^ (9 * (i + 2)) * 1) := by ring
      _ ≤ ((i : ℝ) + 2) * (MBv ^ (9 * (i + 2)) * Wsum) := by
          apply mul_le_mul (by have := Nat.cast_nonneg (α := ℝ) i; linarith) _
            (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left hWsum1 (by positivity)
      _ = (((i : ℝ) + 2) * MBv ^ (9 * (i + 2))) * Wsum := by ring

end CurvatureCoefficientDifferenceJetTower

end TopOrderSeparatedResidualIntegrator

end Spectral
end Analysis
end DifferentialGeometry

end
