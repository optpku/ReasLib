/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Extension

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Convolution.Compactness
import ReasLib.Analysis.Distribution.BoundedVariation.Mollification
import ReasLib.MeasureTheory.Measure.EuclideanDomain
import ReasLib.Topology.MetricSpace.TotallyBounded

/-!
# Compactness of BV closed balls in L¹

On bounded open Euclidean domains of finite measure with a bounded BV extension,
closed balls in BV admit finite and compact `L¹` approximations and have relatively
compact `L¹` images.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Convolution Topology

namespace VariationalRegularization.BV

variable {d : ℕ}

/-- For any positive tolerance, one finite set in `L¹(Ω)` approximates the entire
BV closed ball on a bounded open domain of finite measure with a bounded BV extension.
The ambient extension and the BV translation estimate give uniform mollification error.
Arzelà–Ascoli supplies finite nets for the fixed mollification. -/
theorem exists_finite_toL1_closedBall_net
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ) :
    ∀ ε > 0,
      ∃ t : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
        t.Finite ∧
        ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
          ∃ v ∈ t, dist u.toL1 v < ε := by
  obtain ⟨E, K, C, hK, hC, hext, hsupp, hE⟩ :=
    HasBoundedBVExtension.exists_extension_with_bound Ω
  let B : ℝ := C * max R 0
  have hB : 0 ≤ B := mul_nonneg hC (le_max_right _ _)
  intro ε hε
  let r : ℝ := ε / (2 * (B + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hrB : r * B < ε / 2 := by
    have heq : r * (2 * (B + 1)) = ε := by
      dsimp [r]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨r / 2, r, by positivity, by linarith⟩
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := φ.normed volume
  have hρs : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρi : Integrable ρ := φ.integrable_normed
  obtain ⟨t, ht, hnet⟩ :=
    MeasureTheory.exists_finite_convolution_l1_net Ω hΩ hρc hρs B (half_pos hε)
  refine ⟨t, ht, ?_⟩
  intro u hu
  have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have huB : ‖u‖ ≤ max R 0 := huR.trans (le_max_left _ _)
  have hEu : ‖E u‖ ≤ B := (hE u).trans (mul_le_mul_of_nonneg_left huB hC)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := (E u).toL1
  have hf : Integrable f := BV.integrable_toL1_top (E u)
  have hfB : (∫ x, ‖f x‖) ≤ B := by
    have heq : (∫ x, ‖f x‖) = ‖(E u).toL1‖ := by
      simpa only [domainMeasure_top_eq_volume] using (L1.norm_eq_integral_norm (E u).toL1).symm
    rw [heq]
    exact (BV.normToL1_le (E u)).trans hEu
  obtain ⟨v, hvt, hv⟩ := hnet f hf hfB
  refine ⟨v, hvt, ?_⟩
  have hsupport : ∀ᵐ x ∂volume, x ∉ K → (E u).toL1 x = 0 := by
    simpa only [domainMeasure_top_eq_volume] using hsupp u
  have hsρ : Function.support ρ ⊆ Metric.closedBall 0 r := by
    rw [show Function.support ρ = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r from
      φ.support_normed_eq]
    exact Metric.ball_subset_closedBall
  have herr := BV.integral_norm_sub_convolution_le (E u) hK hsupport hρc hρs
    φ.nonneg_normed φ.integral_normed hsρ
  have hg : Integrable (ρ ⋆ f) :=
    hρi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  let w := restrictL1 Ω (ρ ⋆ f) hg
  have hdist := dist_restrictL1_le_integral Ω u.toL1 hf hg (hext u).symm
  calc
    dist u.toL1 v ≤ dist u.toL1 w + dist w v := dist_triangle _ _ _
    _ ≤ r * B + dist w v := by
      exact add_le_add (hdist.trans (herr.trans (mul_le_mul_of_nonneg_left hEu hr.le))) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hrB hv
    _ = ε := add_halves ε

/-- At every positive tolerance, one compact subset of `L¹(Ω)` approximates the entire
BV closed ball on a bounded open domain of finite measure with a bounded BV extension.
A finite net itself serves as the compact approximating set. -/
theorem exists_compact_toL1_closedBall_approx
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ) :
    ∀ ε > 0,
      ∃ K : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
        IsCompact K ∧
        ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
          ∃ v ∈ K, dist u.toL1 v < ε := by
  intro ε hε
  obtain ⟨t, ht, hcover⟩ := exists_finite_toL1_closedBall_net hΩ R ε hε
  exact ⟨t, ht.isCompact, hcover⟩

/-- The image of a BV closed ball in `L¹(Ω)` is totally bounded on a bounded
BV extension domain. -/
theorem totallyBounded_toL1_closedBall
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ) :
    TotallyBounded (BV.toL1 '' Metric.closedBall (0 : BV Ω) R) := by
  apply Metric.totallyBounded_of_compactApproximation
  intro ε hε
  obtain ⟨K, hK, hcover⟩ := exists_compact_toL1_closedBall_approx hΩ R ε hε
  refine ⟨K, hK, ?_⟩
  rintro x ⟨u, hu, rfl⟩
  exact hcover hu

/-- The `L¹` image of a BV closed ball has compact closure on a bounded
BV extension domain. -/
theorem isCompact_closure_toL1_closedBall
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    [HasBoundedBVExtension Ω]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R : ℝ) :
    IsCompact (closure (BV.toL1 '' Metric.closedBall (0 : BV Ω) R)) := by
  -- Completeness of `L¹` turns total boundedness into compactness of the closure.
  exact (totallyBounded_toL1_closedBall hΩ R).closure.isCompact_of_isClosed isClosed_closure

end VariationalRegularization.BV
