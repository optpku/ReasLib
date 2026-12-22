/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.PointwiseBounds.SectionUniformChartCoefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Euclidean.DerivativeComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.RawConnLapL2SobolevBounds.RawTensorConnLapWtwokTwoZeroBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.L2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private noncomputable def tensorPouSobolevNormSqAgg
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) : ℝ≥0∞ :=
  ∑' α : M,
    ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      ∑ j ∈ Finset.range 3,
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
          ∂(volume : Measure EuclN)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensorPouSobolevNorm_one_sq_eq_agg
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    (tensorPouSobolevNorm (I := I) (M := M) g 1 T) ^ 2 =
      tensorPouSobolevNormSqAgg (I := I) (M := M) g T := by
  classical
  rw [tensorPouSobolevNorm_eq]
  set BigSum : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * 1 + 1),
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)
            ∂(volume : Measure EuclN) with hBigSum_def
  have hBigSum_eq : BigSum = tensorPouSobolevNormSqAgg (I := I) (M := M) g T := by
    rw [hBigSum_def]; simp only [tensorPouSobolevNormSqAgg]
  have h_pow : (BigSum ^ (1 / 2 : ℝ)) ^ 2 = BigSum := by
    rw [← ENNReal.rpow_natCast (BigSum ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by push_cast; ring
    rw [h1]; exact ENNReal.rpow_one BigSum
  rw [h_pow, hBigSum_eq]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensorPouSobolevNormSqAgg_eq_finset_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    tensorPouSobolevNormSqAgg (I := I) (M := M) g T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume : Measure EuclN) := by
  classical
  unfold tensorPouSobolevNormSqAgg
  rw [tsum_eq_sum (s := chartAtlasPOUFinset (I := I) (M := M))]
  intro α hα
  have hρ_zero : ∀ x : M,
      (chartAtlasPOU I M α : M → ℝ) x = 0 := fun x =>
    chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
  refine Finset.sum_eq_zero (fun IJ _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h_integrand_zero : ∀ y : EuclN,
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2) = 0 := by
    intro y; rw [hρ_zero]; simp
  have heq : (fun y : EuclN =>
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)) = (fun _ => 0) := by
    funext y; exact h_integrand_zero y
  rw [heq]; simp

private noncomputable def chainLmax : ℝ :=
  max 1 (‖((toEuclidean (E := E)).symm :
      EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 4)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chainLmax_nonneg : (0 : ℝ) ≤ chainLmax (E := E) := by
  unfold chainLmax
  exact le_trans (by linarith : (0 : ℝ) ≤ 1) (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] in
private lemma one_le_chainLmax : (1 : ℝ) ≤ chainLmax (E := E) := by
  unfold chainLmax; exact le_max_left _ _

omit [NeZero (Module.finrank ℝ E)] in
private lemma chain_Lop_two_le_Lmax :
    ‖((toEuclidean (E := E)).symm :
        EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 2 ≤ chainLmax (E := E) := by
  set Lop : ℝ := ‖((toEuclidean (E := E)).symm :
      EuclN ≃L[ℝ] E).toContinuousLinearMap‖ with hLop_def
  have hLop_nn : 0 ≤ Lop := by rw [hLop_def]; exact norm_nonneg _
  by_cases h_Lop_le_one : Lop ≤ 1
  · have h_Lop2_le_one : Lop ^ 2 ≤ 1 := by
      have h_sq : Lop ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hLop_nn h_Lop_le_one 2
      simpa using h_sq
    exact le_trans h_Lop2_le_one (one_le_chainLmax (E := E))
  · have h_one_lt_Lop : (1 : ℝ) < Lop := lt_of_not_ge h_Lop_le_one
    have h_one_le_Lop : (1 : ℝ) ≤ Lop := le_of_lt h_one_lt_Lop
    have h_Lop2_le_Lop4 : Lop ^ 2 ≤ Lop ^ 4 :=
      pow_le_pow_right₀ h_one_le_Lop (by norm_num : 2 ≤ 4)
    unfold chainLmax
    exact le_trans h_Lop2_le_Lop4 (le_max_right _ _)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chain_Lop_four_le_Lmax :
    ‖((toEuclidean (E := E)).symm :
        EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 4 ≤ chainLmax (E := E) := by
  unfold chainLmax; exact le_max_right _ _

theorem tensorChartComp_rawConnLap_sq_le_pou_pouSobolev_summand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (y : EuclN),
        (tensorChartComp (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2 ≤
          K *
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
                ∑ j ∈ Finset.range 3,
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
  classical
  set n : ℕ := Module.finrank ℝ E
  have h_each : ∀ idx : Fin r → Fin n, ∀ jdx : Fin s → Fin n,
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ (T₀ : SmoothCcTensor g r s),
          ∀ (b : M),
            b ∈ tsupport (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
              chartLeviCivitaGoodSet (I := I) α →
            (tensorChartComponentRaw (I := I) (M := M) g r s
                (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤
              K * (∑ Idx' : Fin r → Fin n,
                    ∑ Jdx' : Fin s → Fin n,
                      ((‖iteratedFDeriv ℝ 2
                          (chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M) g r s
                              T₀ α Idx' Jdx'))
                          ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                      (‖fderiv ℝ
                          (chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M) g r s
                              T₀ α Idx' Jdx'))
                          ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                      (chartPushedRaw I α
                         (tensorChartComponentRaw (I := I) (M := M) g r s
                           T₀ α Idx' Jdx')
                         ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)) :=
    fun idx jdx =>
      rawTensorConnLap_chartα_coeffs_uniform_bound_on_pouTsupport_T0_uniform
        (I := I) (M := M) g r s α idx jdx
  choose K_pt hK_pt_nn hK_pt_le using h_each
  set K_max : ℝ :=
    (Finset.univ : Finset ((Fin r → Fin n) × (Fin s → Fin n))).sup'
      Finset.univ_nonempty (fun p => K_pt p.1 p.2) with hK_max_def
  have hK_max_nn : 0 ≤ K_max := by
    rw [hK_max_def]
    obtain ⟨p₀, hp₀⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset
        ((Fin r → Fin n) × (Fin s → Fin n))).Nonempty)
    exact le_trans (hK_pt_nn p₀.1 p₀.2)
      (Finset.le_sup' (f := fun p => K_pt p.1 p.2) hp₀)
  have hK_pt_le_max : ∀ idx jdx, K_pt idx jdx ≤ K_max := by
    intro idx jdx
    rw [hK_max_def]
    exact Finset.le_sup' (f := fun p => K_pt p.1 p.2)
      (Finset.mem_univ (⟨idx, jdx⟩ : (Fin r → Fin n) × (Fin s → Fin n)))
  set Lmax : ℝ := chainLmax (E := E) with hLmax_def
  have hLmax_nn : 0 ≤ Lmax := chainLmax_nonneg
  have h_one_le_Lmax : (1 : ℝ) ≤ Lmax := one_le_chainLmax
  refine ⟨K_max * Lmax * 3, by positivity, ?_⟩
  intro T Idx Jdx y
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  set ρ : ℝ := (chartAtlasPOU I M α : M → ℝ) b with hρ_def
  have hρ_nn : 0 ≤ ρ := (chartAtlasPOU I M).nonneg α b
  have hρ_le_one : ρ ≤ 1 := (chartAtlasPOU I M).le_one α b
  set RHS_pouSobolev : ℝ :=
    ∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
      ∑ j ∈ Finset.range 3,
        ‖iteratedFDeriv ℝ j
            ((tensorChartComponentRaw (I := I) (M := M) g r s
                  T α IJ'.1 IJ'.2)
              ∘ (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ ^ 2 with hRHS_def
  have hRHS_nn : 0 ≤ RHS_pouSobolev := by
    rw [hRHS_def]
    refine Finset.sum_nonneg (fun _ _ => ?_)
    refine Finset.sum_nonneg (fun _ _ => ?_)
    exact sq_nonneg _
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  swap
  · have h_zero :
        tensorChartComp (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y = 0 :=
      tensorChartComp_apply_of_notMem (I := I) (M := M) g r s
        (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx hy
    rw [h_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine mul_nonneg ?_ (mul_nonneg hρ_nn hRHS_nn)
    positivity
  have hb_chart_source : b ∈ (chartAt H α).source := by
    rw [hb_def]
    have h_in_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm] at hy
      exact hy
    have h_ext : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
        (extChartAt I α).source := (extChartAt I α).map_target h_in_target
    rwa [extChartAt_source] at h_ext
  have hb_extSource : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hb_chart_source
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α]
    exact hb_extSource
  have h_lhs_eq :
      tensorChartComp (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y =
        ρ * tensorChartComponentRaw (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx b := by
    rw [tensorChartComp_apply_of_mem (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx hy]
    unfold tensorChartComponentPou
    rfl
  have h_lhs_sq_eq :
      (tensorChartComp (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2 =
        ρ ^ 2 *
          (tensorChartComponentRaw (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx b) ^ 2 := by
    rw [h_lhs_eq, mul_pow]
  by_cases hb_support : b ∈ tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  swap
  · have hρ_zero : ρ = 0 := image_eq_zero_of_notMem_tsupport hb_support
    have h_LHS_zero :
        (tensorChartComp (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2 = 0 := by
      rw [h_lhs_sq_eq, hρ_zero]; ring
    rw [h_LHS_zero]
    refine mul_nonneg ?_ (mul_nonneg hρ_nn hRHS_nn)
    positivity
  have hb_inter : b ∈ tsupport
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
        chartLeviCivitaGoodSet (I := I) α := ⟨hb_support, hb_good⟩
  have h_raw_sq_bound := hK_pt_le Idx Jdx T b hb_inter
  have h_extAt_b : (extChartAt I α) b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]
    have h_in_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm] at hy
      exact hy
    exact (extChartAt I α).right_inv h_in_target
  have h_to_b : (toEuclidean (E := E)) ((extChartAt I α) b) = y := by
    rw [h_extAt_b]
    exact (toEuclidean (E := E)).apply_symm_apply y
  have h_per_pair : ∀ Idx' : Fin r → Fin n, ∀ Jdx' : Fin s → Fin n,
      (‖iteratedFDeriv ℝ 2
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              T α Idx' Jdx'))
          ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
      (‖fderiv ℝ
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              T α Idx' Jdx'))
          ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
      (chartPushedRaw I α
         (tensorChartComponentRaw (I := I) (M := M) g r s
           T α Idx' Jdx')
         ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2 ≤
      Lmax *
        ∑ j ∈ Finset.range 3,
          ‖iteratedFDeriv ℝ j
              ((tensorChartComponentRaw (I := I) (M := M) g r s
                  T α Idx' Jdx')
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
    intro Idx' Jdx'
    rw [h_to_b]
    have hcontDiff :
        ContDiffOn ℝ ∞
          ((tensorChartComponentRaw (I := I) (M := M) g r s
              T α Idx' Jdx') ∘ (extChartAt I α).symm)
          (extChartAt I α).target := by
      have hraw_source : ContMDiffOn I 𝓘(ℝ) ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')
          ((chartAt H α).source) :=
        tensorChartComponentRaw_contMDiffOn_chart_source (I := I) (M := M)
          g r s T α Idx' Jdx'
      have hraw_extsrc : ContMDiffOn I 𝓘(ℝ) ∞
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')
          ((extChartAt I α).source) := by
        rw [extChartAt_source]; exact hraw_source
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
          (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
      have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
          (extChartAt I α).source := fun y' hy' => (extChartAt I α).map_target hy'
      exact (hraw_extsrc.comp hsymm hmaps).contDiffOn
    have h0 :
        (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') y) ^ 2 =
          ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')
              ∘ (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y) ^ 2 := by
      have := chartPushedRaw_sq_eq_compositionSq (I := I) (M := M)
        (E := E) (α := α)
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') hy
      simp only [Function.comp] at this ⊢
      exact this
    have h1 :
        ‖fderiv ℝ
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')) y‖
          ^ 2 ≤
        (‖((toEuclidean (E := E)).symm :
            EuclN ≃L[ℝ] E).toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ
            ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ ^ 2 :=
      fderiv_chartPushedRaw_sq_le_compFderivSq (I := I) (M := M) (E := E) α
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')
        hy
    have h2 :
        ‖iteratedFDeriv ℝ 2
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')) y‖
          ^ 2 ≤
        (‖((toEuclidean (E := E)).symm :
            EuclN ≃L[ℝ] E).toContinuousLinearMap‖) ^ 4 *
        ‖iteratedFDeriv ℝ 2
            ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ ^ 2 :=
      iteratedFDeriv_two_chartPushedRaw_sq_le_compIterSq (I := I) (M := M) (E := E) α
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')
        hy
    have hLop2_le_Lmax := chain_Lop_two_le_Lmax (E := E)
    have hLop4_le_Lmax := chain_Lop_four_le_Lmax (E := E)
    have h_iterFD0 :
        ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
            (extChartAt I α).symm) ((toEuclidean (E := E)).symm y) =
          iteratedFDeriv ℝ 0
            ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y) 0 := by
      rw [iteratedFDeriv_zero_apply]
    have h_iterFD0_norm :
        ‖iteratedFDeriv ℝ 0
            ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ =
          ‖((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm) ((toEuclidean (E := E)).symm y)‖ := by
      rw [norm_iteratedFDeriv_zero]
    have h0_le :
        (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') y) ^ 2 ≤
          Lmax *
            ‖iteratedFDeriv ℝ 0
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                  (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
      rw [h0]
      have h_abs_sq :
          ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm) ((toEuclidean (E := E)).symm y) ^ 2 =
            ‖((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm) ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      rw [h_abs_sq, ← h_iterFD0_norm]
      calc ‖iteratedFDeriv ℝ 0
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2
          = 1 * ‖iteratedFDeriv ℝ 0
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := by ring
        _ ≤ Lmax * ‖iteratedFDeriv ℝ 0
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right one_le_chainLmax (sq_nonneg _)
    have h_fderiv_eq_iterFD1 :
        ‖fderiv ℝ
            ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
              (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ =
          ‖iteratedFDeriv ℝ 1
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ := by
      rw [norm_iteratedFDeriv_one]
    have h1_le :
        ‖fderiv ℝ
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')) y‖
          ^ 2 ≤
        Lmax *
          ‖iteratedFDeriv ℝ 1
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
      refine le_trans h1 ?_
      rw [← h_fderiv_eq_iterFD1]
      exact mul_le_mul_of_nonneg_right hLop2_le_Lmax (sq_nonneg _)
    have h2_le :
        ‖iteratedFDeriv ℝ 2
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')) y‖
          ^ 2 ≤
        Lmax *
          ‖iteratedFDeriv ℝ 2
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
      refine le_trans h2 ?_
      exact mul_le_mul_of_nonneg_right hLop4_le_Lmax (sq_nonneg _)
    have h_sum_three :
        Lmax *
            ‖iteratedFDeriv ℝ 0
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                  (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 +
          (Lmax *
              ‖iteratedFDeriv ℝ 1
                  ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                    (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2 +
            Lmax *
              ‖iteratedFDeriv ℝ 2
                  ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                    (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2) =
          Lmax *
            (∑ j ∈ Finset.range 3,
              ‖iteratedFDeriv ℝ j
                  ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                    (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
      rw [show (Finset.range 3) =
          (insert 0 (insert 1 ({2} : Finset ℕ))) from by decide]
      rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ insert 1 ({2} : Finset ℕ))]
      rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ))]
      rw [Finset.sum_singleton]
      ring
    calc (‖iteratedFDeriv ℝ 2
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')) y‖) ^ 2 +
          (‖fderiv ℝ
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')) y‖) ^ 2 +
          (chartPushedRaw I α
             (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') y) ^ 2
        ≤ Lmax *
            ‖iteratedFDeriv ℝ 2
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                  (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 +
          (Lmax *
            ‖iteratedFDeriv ℝ 1
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                  (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 +
          Lmax *
            ‖iteratedFDeriv ℝ 0
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                  (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
            have := add_le_add (add_le_add h2_le h1_le) h0_le
            linarith
      _ = Lmax *
            (∑ j ∈ Finset.range 3,
              ‖iteratedFDeriv ℝ j
                  ((tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') ∘
                    (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
            rw [show (Finset.range 3) =
                (insert 0 (insert 1 ({2} : Finset ℕ))) from by decide]
            rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ insert 1 ({2} : Finset ℕ))]
            rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ))]
            rw [Finset.sum_singleton]
            ring
  have h_sum_pairs :
      ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
        ((‖iteratedFDeriv ℝ 2
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s
                T α Idx' Jdx'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
        (‖fderiv ℝ
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s
                T α Idx' Jdx'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
        (chartPushedRaw I α
           (tensorChartComponentRaw (I := I) (M := M) g r s
             T α Idx' Jdx')
           ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2) ≤
        Lmax * RHS_pouSobolev := by
    have h_sum :
        ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
          ((‖iteratedFDeriv ℝ 2
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s
                  T α Idx' Jdx'))
              ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
          (‖fderiv ℝ
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s
                  T α Idx' Jdx'))
              ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
          (chartPushedRaw I α
             (tensorChartComponentRaw (I := I) (M := M) g r s
               T α Idx' Jdx')
             ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2) ≤
          ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
            Lmax *
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s
                        T α Idx' Jdx')
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
      refine Finset.sum_le_sum (fun Idx' _ => ?_)
      refine Finset.sum_le_sum (fun Jdx' _ => ?_)
      exact h_per_pair Idx' Jdx'
    refine le_trans h_sum ?_
    rw [show (fun Idx' : Fin r → Fin n => ∑ Jdx' : Fin s → Fin n,
        Lmax *
          ∑ j ∈ Finset.range 3,
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s
                    T α Idx' Jdx')
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2) =
        (fun Idx' : Fin r → Fin n =>
          Lmax * ∑ Jdx' : Fin s → Fin n,
            ∑ j ∈ Finset.range 3,
              ‖iteratedFDeriv ℝ j
                  ((tensorChartComponentRaw (I := I) (M := M) g r s
                      T α Idx' Jdx')
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2) from by
      funext Idx'
      rw [Finset.mul_sum]]
    rw [show ∑ Idx' : Fin r → Fin n,
            Lmax * ∑ Jdx' : Fin s → Fin n,
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s
                        T α Idx' Jdx')
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2 =
        Lmax * ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
            ∑ j ∈ Finset.range 3,
              ‖iteratedFDeriv ℝ j
                  ((tensorChartComponentRaw (I := I) (M := M) g r s
                      T α Idx' Jdx')
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2 from by
      rw [Finset.mul_sum]]
    refine mul_le_mul_of_nonneg_left ?_ hLmax_nn
    rw [hRHS_def]
    rw [← Finset.sum_product']
    exact le_refl _
  have h_K_pt_le_max_idxJdx : K_pt Idx Jdx ≤ K_max := hK_pt_le_max Idx Jdx
  have h_Spairs_nn :
      0 ≤ ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
        ((‖iteratedFDeriv ℝ 2
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s
                T α Idx' Jdx'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
        (‖fderiv ℝ
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s
                T α Idx' Jdx'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
        (chartPushedRaw I α
           (tensorChartComponentRaw (I := I) (M := M) g r s
             T α Idx' Jdx')
           ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2) := by
    refine Finset.sum_nonneg (fun _ _ => ?_)
    refine Finset.sum_nonneg (fun _ _ => ?_)
    positivity
  have h_raw_sq_bound_max :
      (tensorChartComponentRaw (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx b) ^ 2 ≤
        K_max *
          ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
            ((‖iteratedFDeriv ℝ 2
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s
                    T α Idx' Jdx'))
                ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
            (‖fderiv ℝ
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s
                    T α Idx' Jdx'))
                ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
            (chartPushedRaw I α
               (tensorChartComponentRaw (I := I) (M := M) g r s
                 T α Idx' Jdx')
               ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2) :=
    le_trans h_raw_sq_bound
      (mul_le_mul_of_nonneg_right h_K_pt_le_max_idxJdx h_Spairs_nn)
  have hρ_sq_nn : 0 ≤ ρ ^ 2 := sq_nonneg _
  have h_lhs_sq_le_pre :
      (tensorChartComp (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2 ≤
        ρ ^ 2 *
          (K_max *
            ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
              ((‖iteratedFDeriv ℝ 2
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s
                      T α Idx' Jdx'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
              (‖fderiv ℝ
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s
                      T α Idx' Jdx'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
              (chartPushedRaw I α
                 (tensorChartComponentRaw (I := I) (M := M) g r s
                   T α Idx' Jdx')
                 ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)) := by
    rw [h_lhs_sq_eq]
    exact mul_le_mul_of_nonneg_left h_raw_sq_bound_max hρ_sq_nn
  have hρ_sq_le_ρ : ρ ^ 2 ≤ ρ := by
    have h_mul : ρ * ρ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ_le_one hρ_nn
    rw [mul_one] at h_mul
    have h_sq_eq : ρ ^ 2 = ρ * ρ := sq ρ
    rw [h_sq_eq]
    exact h_mul
  have h_K_max_nn := hK_max_nn
  have h_chain_bound :
      ρ ^ 2 *
        (K_max *
          ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
            ((‖iteratedFDeriv ℝ 2
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s
                    T α Idx' Jdx'))
                ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
            (‖fderiv ℝ
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s
                    T α Idx' Jdx'))
                ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
            (chartPushedRaw I α
               (tensorChartComponentRaw (I := I) (M := M) g r s
                 T α Idx' Jdx')
               ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)) ≤
        ρ ^ 2 * (K_max * (Lmax * RHS_pouSobolev)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h_sum_pairs h_K_max_nn) hρ_sq_nn
  have h_step1 :
      ρ ^ 2 * (K_max * (Lmax * RHS_pouSobolev)) =
        K_max * Lmax * (ρ ^ 2 * RHS_pouSobolev) := by ring
  have h_step2 :
      K_max * Lmax * (ρ ^ 2 * RHS_pouSobolev) ≤
        K_max * Lmax * (ρ * RHS_pouSobolev) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hρ_sq_le_ρ hRHS_nn)
      (mul_nonneg h_K_max_nn hLmax_nn)
  have h_step3 :
      K_max * Lmax * (ρ * RHS_pouSobolev) ≤
        K_max * Lmax * 3 * (ρ * RHS_pouSobolev) := by
    have h_ρRHS_nn : 0 ≤ ρ * RHS_pouSobolev := mul_nonneg hρ_nn hRHS_nn
    have h : K_max * Lmax ≤ K_max * Lmax * 3 := by
      have : K_max * Lmax * 1 ≤ K_max * Lmax * 3 := by
        refine mul_le_mul_of_nonneg_left (by norm_num) ?_
        exact mul_nonneg h_K_max_nn hLmax_nn
      simpa using this
    exact mul_le_mul_of_nonneg_right h h_ρRHS_nn
  calc (tensorChartComp (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2
      ≤ ρ ^ 2 *
          (K_max *
            ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
              ((‖iteratedFDeriv ℝ 2
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s
                      T α Idx' Jdx'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
              (‖fderiv ℝ
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s
                      T α Idx' Jdx'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
              (chartPushedRaw I α
                 (tensorChartComponentRaw (I := I) (M := M) g r s
                   T α Idx' Jdx')
                 ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)) :=
        h_lhs_sq_le_pre
    _ ≤ ρ ^ 2 * (K_max * (Lmax * RHS_pouSobolev)) := h_chain_bound
    _ = K_max * Lmax * (ρ ^ 2 * RHS_pouSobolev) := h_step1
    _ ≤ K_max * Lmax * (ρ * RHS_pouSobolev) := h_step2
    _ ≤ K_max * Lmax * 3 * (ρ * RHS_pouSobolev) := h_step3
    _ = K_max * Lmax * 3 * (ρ * RHS_pouSobolev) := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
private lemma pouWeightedSummand_aemeasurable_on_chartTarget
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s)
    (α : M)
    (IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))
    (j : ℕ) :
    AEMeasurable
      (fun y : EuclN => ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2))
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_iterFD_cont :
      ContinuousOn
        (fun y' : E => iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
            (extChartAt I α).symm)
          y')
        ((extChartAt I α).target) :=
    iteratedFDeriv_tensorChartComponentRaw_comp_symm_continuousOn
      (I := I) (M := M) g r s T α IJ.1 IJ.2 j
  have h_toEucl_symm_cont : Continuous ((toEuclidean (E := E)).symm) :=
    (toEuclidean (E := E)).symm.continuous
  have h_eq_preimage :
      chartTargetEuclid (I := I) (M := M) α =
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target :=
    chartTargetEuclid_eq_preimage_symm (I := I) (M := M) α
  have h_maps :
      Set.MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (chartTargetEuclid (I := I) (M := M) α) ((extChartAt I α).target) := by
    intro y hy
    rw [h_eq_preimage] at hy
    exact hy
  have h_iterFD_comp_cont :
      ContinuousOn
        (fun y : EuclN => iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
            (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_iterFD_cont.comp h_toEucl_symm_cont.continuousOn h_maps
  have h_norm_sq_cont :
      ContinuousOn
        (fun y : EuclN => ‖iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
            (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)‖ ^ 2)
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_iterFD_comp_cont.norm.pow 2
  have h_pou_cont : Continuous (fun b : M => (chartAtlasPOU I M α : M → ℝ) b) :=
    (chartAtlasPOU I M α).contMDiff.continuous
  have h_extSymm_cont :
      ContinuousOn (fun y : E => (extChartAt I α).symm y) ((extChartAt I α).target) :=
    continuousOn_extChartAt_symm (I := I) α
  have h_pou_comp_cont :
      ContinuousOn
        (fun y : EuclN => (chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) := by
    have h_inner_cont :
        ContinuousOn
          (fun y : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTargetEuclid (I := I) (M := M) α) :=
      h_extSymm_cont.comp h_toEucl_symm_cont.continuousOn h_maps
    exact h_pou_cont.comp_continuousOn h_inner_cont
  have h_prod_cont :
      ContinuousOn
        (fun y : EuclN =>
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_pou_comp_cont.mul h_norm_sq_cont
  have h_meas_set :
      MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_prod_aemeas :
      AEMeasurable
        (fun y : EuclN =>
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
    h_prod_cont.aemeasurable h_meas_set
  exact ENNReal.measurable_ofReal.comp_aemeasurable h_prod_aemeas

private lemma sq_eLpNorm_tensorChartComp_le_pou_summand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        (eLpNorm
            (tensorChartComp (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α))) ^ 2 ≤
          ENNReal.ofReal K *
            (∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (((chartAtlasPOU I M α : M → ℝ)
                        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2
                            ∘ (extChartAt I α).symm)
                          ((toEuclidean (E := E)).symm y)‖ ^ 2)
                  ∂(volume : Measure EuclN)) := by
  classical
  obtain ⟨K, hK_nn, hK_bound⟩ :=
    tensorChartComp_rawConnLap_sq_le_pou_pouSobolev_summand
      (I := I) (M := M) g r s α
  refine ⟨K, hK_nn, ?_⟩
  intro T Idx Jdx
  have h_sq_eLp :
      (eLpNorm
          (tensorChartComp (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))) ^ 2 =
      ∫⁻ y, ENNReal.ofReal
          ((tensorChartComp (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2)
          ∂((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) :=
    eLpNorm_two_pow_two_real
      ((tensorChartComp_continuous (I := I) (M := M) g r s
        (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx).measurable.aestronglyMeasurable)
  rw [h_sq_eLp]
  set μ : Measure EuclN :=
    (volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α)
    with hμ_def
  have h_pt : ∀ y : EuclN,
      ENNReal.ofReal
          ((tensorChartComp (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2) ≤
        ENNReal.ofReal
          (K *
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
                ∑ j ∈ Finset.range 3,
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)) := by
    intro y
    exact ENNReal.ofReal_le_ofReal (hK_bound T Idx Jdx y)
  have h_int_le :
      ∫⁻ y, ENNReal.ofReal
          ((tensorChartComp (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal
          (K *
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
                ∑ j ∈ Finset.range 3,
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)) ∂μ :=
    lintegral_mono h_pt
  refine le_trans h_int_le ?_
  have h_pou_nn : ∀ y : EuclN,
      0 ≤ (chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := fun y =>
    (chartAtlasPOU I M).nonneg α _
  have h_summand_nn : ∀ y : EuclN, ∀ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)), ∀ j ∈ Finset.range 3,
      0 ≤ ‖iteratedFDeriv ℝ j
          ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
            ∘ (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)‖ ^ 2 := fun _ _ _ _ => sq_nonneg _
  have h_inner_sum_nn : ∀ y : EuclN,
      0 ≤ ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range 3,
          ‖iteratedFDeriv ℝ j
              ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := fun y => by
    refine Finset.sum_nonneg (fun IJ' _ => ?_)
    refine Finset.sum_nonneg (fun j hj => ?_)
    exact h_summand_nn y IJ' j hj
  have h_prod_inner_nn : ∀ y : EuclN,
      0 ≤ ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2 := fun y =>
    mul_nonneg (h_pou_nn y) (h_inner_sum_nn y)
  have h_ofReal_mul : ∀ y : EuclN,
      ENNReal.ofReal
        (K *
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)) =
      ENNReal.ofReal K *
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) := fun y =>
    ENNReal.ofReal_mul hK_nn
  have h_distrib : ∀ y : EuclN,
      ((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 =
      ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range 3,
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun IJ' _ => ?_)
    rw [Finset.mul_sum]
  have h_inner_summand_nn : ∀ y : EuclN, ∀ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)), ∀ j ∈ Finset.range 3,
      0 ≤ ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 :=
    fun y IJ' j _ => mul_nonneg (h_pou_nn y) (sq_nonneg _)
  have h_integrand_eq : ∀ y : EuclN,
      ENNReal.ofReal
        (K *
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)) =
      ENNReal.ofReal K *
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
    intro y
    rw [h_ofReal_mul y, h_distrib y]
    have h_outer_nn : ∀ IJ' ∈ (Finset.univ :
        Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)))),
        0 ≤ ∑ j ∈ Finset.range 3,
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
      intro IJ' _
      refine Finset.sum_nonneg (fun j hj => ?_)
      exact h_inner_summand_nn y IJ' j hj
    rw [ENNReal.ofReal_sum_of_nonneg h_outer_nn]
    refine congrArg (fun z => ENNReal.ofReal K * z) ?_
    refine Finset.sum_congr rfl (fun IJ' _ => ?_)
    refine (ENNReal.ofReal_sum_of_nonneg (fun j hj =>
      h_inner_summand_nn y IJ' j hj))
  rw [show
      (fun y : EuclN => ENNReal.ofReal
        (K *
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2))) =
      (fun y : EuclN => ENNReal.ofReal K *
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)) from by
    funext y; exact h_integrand_eq y]
  rw [lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have h_swap_IJ :
      ∫⁻ y, ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ =
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∫⁻ y,
            ∑ j ∈ Finset.range 3,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ := by
    refine lintegral_finsetSum' _ (fun IJ' _ => ?_)
    refine Finset.aemeasurable_fun_sum _ (fun j _ => ?_)
    exact pouWeightedSummand_aemeasurable_on_chartTarget
      (I := I) (M := M) g r s T α IJ' j
  rw [h_swap_IJ]
  refine Finset.sum_le_sum (fun IJ' _ => ?_)
  have h_swap_j :
      ∫⁻ y, ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ =
        ∑ j ∈ Finset.range 3,
          ∫⁻ y, ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ := by
    refine lintegral_finsetSum' _ (fun j _ => ?_)
    exact pouWeightedSummand_aemeasurable_on_chartTarget
      (I := I) (M := M) g r s T α IJ' j
  rw [h_swap_j]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
theorem wtwokTwoNorm_zero_rawTensorConnLap_le_tensorPouSobolevNorm_one
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (T : SmoothCcTensor g r s),
        wtwokTwoNorm (I := I) (M := M) g 0
            (rawTensorConnLapSmooth (I := I) g r s T) ≤
          C * tensorPouSobolevNorm (I := I) (M := M) g 1 T := by
  refine Internal.wtwokTwoNorm_zero_rawTensorConnLap_le_of_chart_bounds
    (I := I) (M := M) g r s (fun T => tensorPouSobolevNorm (I := I) (M := M) g 1 T)
    (fun T => (tensorPouSobolevNorm_one_sq_eq_agg (I := I) (M := M) g T).trans
      (tensorPouSobolevNormSqAgg_eq_finset_sum (I := I) (M := M) g T)) ?_
  intro α
  obtain ⟨K, _, hK⟩ := sq_eLpNorm_tensorChartComp_le_pou_summand (I := I) (M := M) g r s α
  exact ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, hK⟩

end Elliptic
end Analysis
end DifferentialGeometry

end
