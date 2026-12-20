/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.PartitionOfUnitySobolevRegularity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.WeakPartials
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section LowerOrderWkpNormBounds

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma wkpNorm_indicatorFactor_mul_atom_le_uniform
    (α : M) (K : ℕ) {coef : EuclN → ℝ}
    (hcoef : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : EuclN → ℝ},
      MemWkp (d := Module.finrank ℝ E) K 2 G
          (chartTargetEuclid (I := I) (M := M) α) →
      (∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ chartCutoffSupport (I := I) (M := M) α → G y = 0) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => Set.indicator (chartCutoffSupport (I := I) (M := M) α) coef y *
            G y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => Set.indicator (chartCutoffSupport (I := I) (M := M) α) coef y *
              G y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 G
              (chartTargetEuclid (I := I) (M := M) α) := by
  have hΩ := chartTargetEuclid_isOpen (I := I) α
  have hK := chartCutoffSupport_isCompact (I := I) α
  obtain ⟨C, hC, h⟩ := wkpNorm_mul_le_of_eqOn_compact K (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num) hΩ hK (chartCutoffSupport_subset_target (I := I) α)
    hcoef (c := (chartCutoffSupport (I := I) α).indicator coef)
    (fun _ hx => (Set.indicator_of_mem hx coef).symm)
  refine ⟨C, hC.le, fun {G} hG hz => h G hG ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' (hΩ.measurableSet.diff hK.measurableSet)]
  exact ((ae_restrict_iff' hΩ.measurableSet).mp hz).mono fun _ hx hy => hx hy.1 hy.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma wkpNorm_indicatorFactor_mul_atom_le
    (α : M) (K : ℕ) {coef G : EuclN → ℝ}
    (hcoef : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α))
    (hG_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 G
      (chartTargetEuclid (I := I) (M := M) α))
    (hG_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartCutoffSupport (I := I) (M := M) α → G y = 0) :
    MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => Set.indicator (chartCutoffSupport (I := I) (M := M) α) coef y * G y)
        (chartTargetEuclid (I := I) (M := M) α) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => Set.indicator (chartCutoffSupport (I := I) (M := M) α) coef y *
              G y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 G
              (chartTargetEuclid (I := I) (M := M) α) := by
  obtain ⟨C, hC, h⟩ := wkpNorm_indicatorFactor_mul_atom_le_uniform (I := I) α K hcoef
  obtain ⟨hm, hb⟩ := h hG_memWkp hG_zero
  exact ⟨hm, C, hC, hb⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma memWkp_finsetSum
    {α : M} {K : ℕ} {ι : Type*} (T : Finset ι)
    {F : ι → EuclN → ℝ}
    (hF : ∀ j ∈ T, MemWkp (d := Module.finrank ℝ E) K 2 (F j)
      (chartTargetEuclid (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ j ∈ T, F j y) (chartTargetEuclid (I := I) (M := M) α) := by
  exact MemWkp.finset_sum (by norm_num) (chartTargetEuclid_isOpen (I := I) α) T F hF

omit [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma wkpNorm_finsetSum_le_const_mul_atomSum
    {α : M} {K : ℕ} {ι κ : Type*}
    (S : Finset ι) (T : Finset κ) (F : ι → EuclN → ℝ) (atom : κ → EuclN → ℝ)
    (proj : ι → κ) (hproj : ∀ j ∈ S, proj j ∈ T)
    (C : ℝ)
    (hF : ∀ j ∈ S, MemWkp (d := Module.finrank ℝ E) K 2 (F j)
      (chartTargetEuclid (I := I) (M := M) α))
    (h_bd : ∀ j ∈ S,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (F j)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (atom (proj j))
            (chartTargetEuclid (I := I) (M := M) α)) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => ∑ j ∈ S, F j y) (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (C * S.card)
        * ∑ p ∈ T, iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (atom p)
            (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_tri := wkpNorm_sum_le (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open S F hF
  have h_step : ∑ j ∈ S, iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (F j)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ∑ _j ∈ S, ENNReal.ofReal C
        * ∑ p ∈ T, iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (atom p)
            (chartTargetEuclid (I := I) (M := M) α) := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    refine (h_bd j hj).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le)
    exact Finset.single_le_sum
      (f := fun p => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (atom p)
        (chartTargetEuclid (I := I) (M := M) α))
      (fun p _ => zero_le) (hproj j hj)
  refine (h_tri.trans h_step).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm C, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, mul_assoc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg hu_w1p _hu_w1p (since := "2026-12-15")]
lemma hasWeakPartialDeriv_ae_zero_off_of_ae_zero_off
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    (k : Fin (Module.finrank ℝ E))
    {Kc : Set EuclN} (hKc_closed : IsClosed Kc)
    {gp u : EuclN → ℝ}
    (hgp_memLp : MemLp gp 2 ((volume : Measure EuclN).restrict Ω))
    (hgp_weak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
      gp u Ω)
    (_hu_w1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 u Ω)
    (hu_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
      y ∉ Kc → u y = 0) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
      y ∉ Kc → gp y = 0 := by
  exact hgp_weak.ae_zero_off hΩ_open hKc_closed (hgp_memLp.locallyIntegrable (by norm_num)) hu_zero

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma exists_uniform_const_of_finite_wkpNorm_bounds
    {α : M} {K : ℕ} {ι κ : Type*} [Finite ι]
    (F : ι → EuclN → ℝ) (atom : κ → EuclN → ℝ) (proj : ι → κ)
    (h_data : ∀ j : ι, ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (F j)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (atom (proj j))
            (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ι,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (F j)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (atom (proj j))
            (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ j : ι, (h_data j).choose, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun j _ => (h_data j).choose_spec.1)
  · intro j
    refine (h_data j).choose_spec.2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (zero_le)
    refine ENNReal.ofReal_le_ofReal ?_
    exact Finset.single_le_sum
      (f := fun j' => (h_data j').choose)
      (fun j' _ => (h_data j').choose_spec.1) (Finset.mem_univ j)

end LowerOrderWkpNormBounds

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
