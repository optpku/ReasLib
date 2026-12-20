/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Embedding
public import ReasLib.Analysis.Distribution.BoundedVariation.Extension
public import ReasLib.Analysis.Distribution.TotalVariation.BoundedSets

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convolution.Compactness
import ReasLib.Analysis.Distribution.BoundedVariation.Mollification
import ReasLib.MeasureTheory.Function.LpSeminorm
import ReasLib.MeasureTheory.Measure.EuclideanDomain
import ReasLib.Topology.MetricSpace.TotallyBounded

/-!
# Strong compactness of BV images

On bounded open Euclidean domains of finite measure with a bounded BV extension,
closed balls in BV have finite and compact `L¹` approximations and relatively
compact L¹ images. Interpolation extends relative compactness to all strict
subcritical Lᵖ images of BV-bounded families.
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

namespace VariationalRegularization.BVCompactness

open scoped ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

private lemma sub_mem_closedBall_two_mul
    {R : ℝ}
    {u v : BV Ω}
    (hu : u ∈ Metric.closedBall (0 : BV Ω) R)
    (hv : v ∈ Metric.closedBall (0 : BV Ω) R) :
    u - v ∈ Metric.closedBall (0 : BV Ω) (2 * R) := by
  -- Rewrite closed-ball membership as BV norm bounds.
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv ⊢
  -- The BV triangle inequality places the difference inside the doubled-radius ball.
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add hu hv
    _ = 2 * R := by rw [two_mul]

private lemma subcriticalDifference_uniformCriticalBound
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∀ ⦃u v : BV Ω⦄,
        u ∈ Metric.closedBall (0 : BV Ω) R →
        v ∈ Metric.closedBall (0 : BV Ω) R →
        MeasureTheory.eLpNorm (u - v).toL1 (criticalExponent d) (domainMeasure Ω) ≤
          ENNReal.ofReal C := by
  rcases criticalClosedBall_exactBound (d := d) (Ω := Ω) h1d hΩ (2 * R) with ⟨C, hC, hCball⟩
  refine ⟨C, hC, ?_⟩
  intro u v hu hv
  -- Apply the critical estimate on the doubled closed ball.
  exact hCball (sub_mem_closedBall_two_mul hu hv)

private lemma subcriticalDifference_uniformEndpointBound
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∀ ⦃u v : BV Ω⦄,
        u ∈ Metric.closedBall (0 : BV Ω) R →
        v ∈ Metric.closedBall (0 : BV Ω) R →
        ∀ᵐ x ∂domainMeasure Ω, ‖(u - v).toL1 x‖ ≤ C := by
  rcases endpointClosedBall_aeBound (Ω := Ω) hΩ (2 * R) with ⟨C, hC, hCball⟩
  refine ⟨C, hC, ?_⟩
  intro u v hu hv
  -- Apply the essential-supremum bound on the doubled closed ball.
  exact hCball (sub_mem_closedBall_two_mul hu hv)

private lemma subcriticalDifference_dist_eq_eLpNorm
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (u v : BV Ω) :
    dist (toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u)
        (toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp v) =
      (MeasureTheory.eLpNorm
        ((((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
          (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ))
        p (domainMeasure Ω)).toReal ∧
    dist u.toL1 v.toL1 =
      (MeasureTheory.eLpNorm
        ((((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
          (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ))
        1 (domainMeasure Ω)).toReal := by
  constructor
  · -- Identify the Lᵖ difference with the representative of the BV difference.
    let fu := toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u
    let fv := toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp v
    let fuv : (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ :=
      ((fu - fv : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ)
    have hbridge :
        MeasureTheory.eLpNorm
            ((fu : EuclideanSpace ℝ (Fin d) → ℝ) - (fv : EuclideanSpace ℝ (Fin d) → ℝ))
            p (domainMeasure Ω) =
          MeasureTheory.eLpNorm fuv p (domainMeasure Ω) := by
      -- First pass from function subtraction to the underlying `AEEqFun` of the `Lp`
      -- difference, which is the surface where the BV representative law lives.
      exact
        MeasureTheory.eLpNorm_congr_ae
          (by simpa [fu, fv, fuv] using (MeasureTheory.Lp.coeFn_sub fu fv).symm)
    have hrep :
        fuv =
          (((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
            (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
      -- The strict-subcritical embedding difference carries exactly the BV difference
      -- representative supplied by `toSubcriticalLp_sub_toAEEqFun`.
      exact toSubcriticalLp_sub_toAEEqFun hd hΩ hp u v
    rw [MeasureTheory.Lp.dist_def]
    congr 1
    calc
      MeasureTheory.eLpNorm
          ((fu : EuclideanSpace ℝ (Fin d) → ℝ) - (fv : EuclideanSpace ℝ (Fin d) → ℝ))
          p (domainMeasure Ω) =
        MeasureTheory.eLpNorm fuv p (domainMeasure Ω) := hbridge
      _ =
        MeasureTheory.eLpNorm
          ((((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
            (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ)) p (domainMeasure Ω) := by
            simpa using
              congrArg
                (fun z : (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ =>
                  MeasureTheory.eLpNorm z p (domainMeasure Ω))
                hrep
  · -- The same transport now collapses the auxiliary `L¹` distance to the identical BV difference
    -- representative, so both distances are measured on the same function.
    let fuv : (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ :=
      ((u.toL1 - v.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ)
    have hL1 :
        MeasureTheory.eLpNorm
            ((u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ) -
              (v.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))
            1 (domainMeasure Ω) =
          MeasureTheory.eLpNorm
            ((((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
              (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ))
            1 (domainMeasure Ω) := by
      calc
        MeasureTheory.eLpNorm
            ((u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ) -
              (v.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))
            1 (domainMeasure Ω) =
          MeasureTheory.eLpNorm fuv 1 (domainMeasure Ω) := by
            -- The auxiliary `L¹` metric uses the same subtraction bridge as the strict-subcritical
            -- metric, only at exponent `1`.
            exact
              MeasureTheory.eLpNorm_congr_ae
                (by simpa [fuv] using (MeasureTheory.Lp.coeFn_sub u.toL1 v.toL1).symm)
        _ =
          MeasureTheory.eLpNorm
            ((((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
              (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ))
            1 (domainMeasure Ω) := by
            -- `BV.toL1_sub` identifies the auxiliary `L¹` difference with the same BV
            -- representative used on the strict-subcritical side.
            simp only [fuv, BV.toL1_sub]
    simpa [MeasureTheory.Lp.dist_def] using congrArg ENNReal.toReal hL1

private lemma subcriticalDifference_small_of_l1_small_endpoint
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent 1)
    (R : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃u v : BV Ω⦄,
      u ∈ Metric.closedBall (0 : BV Ω) R →
      v ∈ Metric.closedBall (0 : BV Ω) R →
      dist u.toL1 v.toL1 < δ →
      dist (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp u)
        (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp v) < ε := by
  intro ε hε
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨ε, hε, ?_⟩
    intro u v hu hv huv
    have hu_eq :
        toSubcriticalLp (d := 1) (Ω := Ω) (p := (1 : ENNReal)) (Nat.le_refl 1) hΩ hp u = u.toL1 := by
      -- At exponent `1`, the endpoint strict-subcritical embedding is just the canonical `L¹` point.
      apply Subtype.ext
      exact
        toSubcriticalLp_toAEEqFun
          (d := 1) (Ω := Ω) (p := (1 : ENNReal)) (Nat.le_refl 1) hΩ hp u
    have hv_eq :
        toSubcriticalLp (d := 1) (Ω := Ω) (p := (1 : ENNReal)) (Nat.le_refl 1) hΩ hp v = v.toL1 := by
      -- The same identification holds for the second endpoint BV point.
      apply Subtype.ext
      exact
        toSubcriticalLp_toAEEqFun
          (d := 1) (Ω := Ω) (p := (1 : ENNReal)) (Nat.le_refl 1) hΩ hp v
    -- After identifying both strict-subcritical points with their `L¹` representatives, the
    -- required estimate is exactly the assumed `L¹` closeness.
    simpa [hu_eq, hv_eq] using huv
  · have hp_top : p ≠ (⊤ : ENNReal) := by
      -- In dimension `1`, strict subcriticality means exactly `p < ∞`.
      simpa [criticalExponent_one] using (ne_of_lt hp)
    rcases subcriticalDifference_uniformEndpointBound (Ω := Ω) hΩ R with ⟨C, hC, hCball⟩
    let K : ℝ := max C 1
    have hK_nonneg : 0 ≤ K := le_trans hC (le_max_left C 1)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hp_ne_zero : p ≠ 0 := by
      exact (lt_of_lt_of_le zero_lt_one (show (1 : ENNReal) ≤ p from Fact.out)).ne'
    have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
    have hp_toReal_gt_one : 1 < p.toReal := by
      exact
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2
          (lt_of_le_of_ne Fact.out (by simpa [eq_comm] using hp1))
    refine ⟨ε ^ p.toReal / (K ^ (p.toReal - 1) + 1), by positivity, ?_⟩
    intro u v hu hv huv
    let w : (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ :=
      (((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ)
    rcases
        subcriticalDifference_dist_eq_eLpNorm
          (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp u v with
      ⟨hdistp, hdist1⟩
    have hw_bound : ∀ᵐ x ∂domainMeasure Ω, ‖w x‖ ≤ K := by
      filter_upwards [hCball hu hv] with x hx
      exact hx.trans (le_max_left C 1)
    have hpow :
        MeasureTheory.eLpNorm w p (domainMeasure Ω) ^ p.toReal ≤
          ENNReal.ofReal (K ^ (p.toReal - 1)) *
            MeasureTheory.eLpNorm w 1 (domainMeasure Ω) := by
      calc
        MeasureTheory.eLpNorm w p (domainMeasure Ω) ^ p.toReal =
            MeasureTheory.eLpNorm (fun x ↦ ‖w x‖ ^ p.toReal) 1 (domainMeasure Ω) := by
              rw [MeasureTheory.eLpNorm_norm_rpow (f := fun x ↦ w x) (p := (1 : ENNReal))
                (MeasureTheory.Lp.aestronglyMeasurable (u - v).toL1) hp_toReal_pos,
                ENNReal.ofReal_toReal hp_top, one_mul]
        _ ≤ ENNReal.ofReal (K ^ (p.toReal - 1)) *
              MeasureTheory.eLpNorm (fun x ↦ w x) 1 (domainMeasure Ω) :=
            eLpNorm_norm_rpow_one_le_of_ae_bound
              (p := p) Fact.out hp_top hw_bound
        _ = ENNReal.ofReal (K ^ (p.toReal - 1)) *
              MeasureTheory.eLpNorm w 1 (domainMeasure Ω) := by rfl
    have hw_one_ne_top :
        MeasureTheory.eLpNorm w 1 (domainMeasure Ω) ≠ ⊤ := by
      simpa [w, BV.toL1_sub] using MeasureTheory.Lp.eLpNorm_ne_top (u.toL1 - v.toL1)
    have hpow_real :
        (MeasureTheory.eLpNorm w p (domainMeasure Ω)).toReal ^ p.toReal ≤
          K ^ (p.toReal - 1) * (MeasureTheory.eLpNorm w 1 (domainMeasure Ω)).toReal := by
      have hKpow_nonneg : 0 ≤ K ^ (p.toReal - 1) := Real.rpow_nonneg hK_nonneg _
      have hpow_toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_one_ne_top)
          hpow
      simpa [ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hKpow_nonneg] using
        hpow_toReal
    have hdist_pow :
        dist
            (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp u)
            (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp v) ^ p.toReal ≤
          K ^ (p.toReal - 1) * dist u.toL1 v.toL1 := by
      simpa [w, hdistp, hdist1] using hpow_real
    have hdist_pow_lt :
        dist
            (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp u)
            (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp v) ^ p.toReal <
          ε ^ p.toReal := by
      calc
        dist
            (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp u)
            (toSubcriticalLp (d := 1) (Ω := Ω) (p := p) (Nat.le_refl 1) hΩ hp v) ^ p.toReal ≤
          K ^ (p.toReal - 1) * dist u.toL1 v.toL1 := hdist_pow
        _ < K ^ (p.toReal - 1) * (ε ^ p.toReal / (K ^ (p.toReal - 1) + 1)) := by
          gcongr
        _ < ε ^ p.toReal := by
          have hfrac :
              K ^ (p.toReal - 1) / (K ^ (p.toReal - 1) + 1) < 1 := by
            have hpow_nonneg : 0 ≤ K ^ (p.toReal - 1) := Real.rpow_nonneg hK_nonneg _
            have hden_pos : 0 < K ^ (p.toReal - 1) + 1 := by positivity
            exact (div_lt_one hden_pos).2 (by linarith)
          have heps_pow_pos : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε _
          have hmul_lt :
              ε ^ p.toReal * (K ^ (p.toReal - 1) / (K ^ (p.toReal - 1) + 1)) < ε ^ p.toReal := by
            nlinarith [mul_lt_mul_of_pos_left hfrac heps_pow_pos]
          have hrewrite :
              K ^ (p.toReal - 1) * (ε ^ p.toReal / (K ^ (p.toReal - 1) + 1)) =
                ε ^ p.toReal * (K ^ (p.toReal - 1) / (K ^ (p.toReal - 1) + 1)) := by
            ring
          rw [hrewrite]
          exact hmul_lt
    -- Compare `p`-powers on nonnegative distances, then peel off the positive exponent `p.toReal`.
    exact
      (Real.rpow_lt_rpow_iff dist_nonneg (le_of_lt hε) hp_toReal_pos).1
        (by simpa using hdist_pow_lt)

private lemma subcriticalDifference_small_of_l1_small
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (R : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃u v : BV Ω⦄,
      u ∈ Metric.closedBall (0 : BV Ω) R →
      v ∈ Metric.closedBall (0 : BV Ω) R →
      dist u.toL1 v.toL1 < δ →
      dist (toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u)
        (toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp v) < ε := by
  intro ε hε
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨ε, hε, ?_⟩
    intro u v hu hv huv
    have hu_eq :
        toSubcriticalLp (d := d) (Ω := Ω) (p := (1 : ENNReal)) hd hΩ hp u = u.toL1 := by
      -- At exponent `1`, the strict-subcritical embedding is exactly the canonical `L¹` point.
      apply Subtype.ext
      exact toSubcriticalLp_toAEEqFun (d := d) (Ω := Ω) (p := (1 : ENNReal)) hd hΩ hp u
    have hv_eq :
        toSubcriticalLp (d := d) (Ω := Ω) (p := (1 : ENNReal)) hd hΩ hp v = v.toL1 := by
      -- The same identification holds for the second BV point.
      apply Subtype.ext
      exact toSubcriticalLp_toAEEqFun (d := d) (Ω := Ω) (p := (1 : ENNReal)) hd hΩ hp v
    -- After identifying both strict-subcritical points with their `L¹` representatives, the
    -- desired estimate is exactly the assumed `L¹` closeness.
    simpa [hu_eq, hv_eq] using huv
  · -- Interpolate with the endpoint bound when `d = 1` and the finite critical bound otherwise.
    by_cases hd1 : d = 1
    · subst hd1
      exact
        subcriticalDifference_small_of_l1_small_endpoint
          (Ω := Ω) (p := p) hΩ hp R ε hε
    · -- Apply the L¹/Lᵠ interpolation modulus to the BV difference at the finite critical exponent.
      have h1d : 1 < d := lt_of_le_of_ne hd (by simpa [eq_comm] using hd1)
      have hqcrit_top : criticalExponent d ≠ (⊤ : ENNReal) := by
        rw [criticalExponent_eq_div_of_ne_one (d := d) hd1]
        exact ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast Nat.sub_ne_zero_of_lt h1d)
      have hp_top : p ≠ (⊤ : ENNReal) := by
        intro hp_top
        exact (not_lt_of_ge (hp_top ▸ le_top)).elim hp
      have hp_toReal_gt_one : 1 < p.toReal := by
        exact
          (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2
            (lt_of_le_of_ne Fact.out (by simpa [eq_comm] using hp1))
      have hp_toReal_lt_crit :
          p.toReal < (criticalExponent d).toReal := by
        exact (ENNReal.toReal_lt_toReal hp_top hqcrit_top).2 hp
      rcases subcriticalDifference_uniformCriticalBound (d := d) (Ω := Ω) h1d hΩ R with
        ⟨C, hC, hCball⟩
      rcases
          eLpNorm_toReal_lt_of_one_small_of_high_le
            (μ := domainMeasure Ω)
            (p := p)
            (q := criticalExponent d)
            hp_toReal_gt_one
            hp_toReal_lt_crit
            hqcrit_top
            hC
            ε hε with
        ⟨δ, hδ, hδprop⟩
      refine ⟨δ, hδ, ?_⟩
      intro u v hu hv huv
      let w : (EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun x ↦
          ((((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
            (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) x)
      have hw1 : MeasureTheory.MemLp w 1 (domainMeasure Ω) := by
        simpa [w] using MeasureTheory.Lp.memLp ((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
      have hwq :
          MeasureTheory.MemLp w (criticalExponent d) (domainMeasure Ω) := by
        rw [MeasureTheory.memLp_iff]
        exact lt_of_le_of_lt (hCball hu hv) ENNReal.ofReal_lt_top
      rcases
          subcriticalDifference_dist_eq_eLpNorm
            (d := d) (Ω := Ω) (p := p) hd hΩ hp u v with
        ⟨hdistp, hdist1⟩
      have huv' :
          (MeasureTheory.eLpNorm w 1 (domainMeasure Ω)).toReal < δ := by
        simpa [w, hdist1] using huv
      have hdistp' :
          (MeasureTheory.eLpNorm w p (domainMeasure Ω)).toReal < ε :=
        hδprop hw1 hwq (by simpa [w] using hCball hu hv) huv'
      simpa [w, hdistp] using hdistp'

/-- On a bounded open domain of finite measure with bounded BV extension, a BV closed ball
has totally bounded image in Lᵖ for every strictly subcritical exponent `p ≥ 1`. -/
lemma totallyBounded_subcriticalLpImage_closedBall
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (R : ℝ) :
    TotallyBounded (subcriticalLpImage hd hΩ hp (Metric.closedBall (0 : BV Ω) R)) := by
  rw [subcriticalLpImage_eq_image]
  exact Metric.totallyBounded_image_of_dist_control
    (BV.totallyBounded_toL1_closedBall hΩ R)
    (subcriticalDifference_small_of_l1_small hd hΩ hp R)

/-- On a bounded open domain of finite measure with bounded BV extension, the
Lᵖ image of a BV closed ball has compact closure for `1 ≤ p < criticalExponent d`. -/
lemma isCompact_closure_subcriticalLpImage_closedBall
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (R : ℝ) :
    IsCompact (closure (subcriticalLpImage hd hΩ hp (Metric.closedBall (0 : BV Ω) R))) := by
  exact (totallyBounded_subcriticalLpImage_closedBall hd hΩ hp R).closure.isCompact_of_isClosed
    isClosed_closure

/-- On a bounded open domain of finite measure with bounded BV extension in positive
dimension, a BV-bounded family has compact closure in Lᵖ for every exponent
`1 ≤ p < criticalExponent d`. -/
theorem isCompact_closure_subcriticalLpImage
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (hS : IsBVBounded (BV.toL1 '' S))
    (hp : p < criticalExponent d) :
    IsCompact (closure (subcriticalLpImage hd hΩ hp S)) := by
  -- The BV-bounded family lies in a single BV closed ball.
  rcases BV.subset_closedBall_of_isBVBounded S hS with ⟨R, hR⟩
  have hmono :
      subcriticalLpImage hd hΩ hp S ⊆
        subcriticalLpImage hd hΩ hp (Metric.closedBall (0 : BV Ω) R) := by
    exact subcriticalLpImage_mono (d := d) (Ω := Ω) (p := p) hd hΩ hp hR
  -- The closure of the smaller image is a closed subset of the compact closed-ball image.
  exact
    (isCompact_closure_subcriticalLpImage_closedBall (d := d) (Ω := Ω) (p := p) hd hΩ hp R).of_isClosed_subset
      isClosed_closure (closure_mono hmono)

end VariationalRegularization.BVCompactness
