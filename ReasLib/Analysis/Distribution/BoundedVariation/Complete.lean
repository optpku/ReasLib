/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed
public import ReasLib.Analysis.Distribution.TotalVariation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of bounded variation

On an open Euclidean domain `Ω`, the space `BV(Ω)` is complete for the norm
given by the sum of the `L¹` norm and distributional total variation.
A Cauchy sequence first converges in `L¹`. Lower semicontinuity of total
variation puts the limit in `BV(Ω)` and passes the Cauchy bound on variation
of differences to the limit.
-/

public section

namespace VariationalRegularization.BV

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- On an open Euclidean domain `Ω`, the bounded-variation space `BV(Ω)` is complete
for the norm given by the sum of the `L¹(Ω)` norm and distributional total variation. -/
theorem completeSpace : CompleteSpace (BV(Ω)) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  -- First pass to the `L¹(Ω)` limit through the continuous projection.
  have hCauchyL1 : CauchySeq (fun n ↦ (u n).toL1) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (u m) (u n) < ε := hN m hm n hn
    have hnorm : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hdist
    have hL1 : ‖(u m - u n).toL1‖ ≤ ‖u m - u n‖ := BV.normToL1_le (u m - u n)
    have : ‖(u m).toL1 - (u n).toL1‖ < ε := by
      simpa only [BV.toL1_sub] using lt_of_le_of_lt hL1 hnorm
    simpa [dist_eq_norm] using this
  obtain ⟨g, hg⟩ :
      ∃ g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω),
        Filter.Tendsto (fun n ↦ (u n).toL1) Filter.atTop (nhds g) :=
    cauchySeq_tendsto_of_complete hCauchyL1
  -- A Cauchy BV sequence has an eventually bounded BV norm, hence an eventually bounded raw TV.
  rcases Metric.cauchySeq_iff'.1 hu 1 zero_lt_one with ⟨N, hN⟩
  let B : ℝ := ‖u N‖ + 1
  have hnorm_tail : ∀ᶠ n in Filter.atTop, ‖u n‖ ≤ B := by
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (u n) (u N) < 1 := hN n hn
    have hnorm : ‖u n - u N‖ < 1 := by simpa [dist_eq_norm] using hdist
    exact le_of_lt <| calc
      ‖u n‖ ≤ ‖u n - u N‖ + ‖u N‖ := by
        simpa only [sub_add_cancel] using
          (_root_.norm_add_le (u n - u N) (u N))
      _ < 1 + ‖u N‖ := by linarith
      _ = B := by simp [B, add_comm]
  have htv_tail :
      ∀ᶠ n in Filter.atTop, VariationalRegularization.totalVariation ((u n).toL1) ≤ (B : EReal) := by
    filter_upwards [hnorm_tail] with n hn
    exact (BV.lpTotalVariation_le_coe_norm (u n)).trans (by exact_mod_cast hn)
  have hliminf_bound :
      Filter.liminf (fun n ↦ VariationalRegularization.totalVariation ((u n).toL1))
        Filter.atTop ≤ (B : EReal) := by
    refine Filter.liminf_le_of_le
      (u := fun n ↦ VariationalRegularization.totalVariation ((u n).toL1)) (by isBoundedDefault) ?_
    intro b hb
    rcases (hb.and htv_tail).exists with ⟨n, hbn, hntv⟩
    exact hbn.trans hntv
  -- Lower semicontinuity keeps the `L¹(Ω)` limit inside `BV(Ω)`.
  have htv_g :
      VariationalRegularization.totalVariation g ≤
        Filter.liminf (fun n ↦ VariationalRegularization.totalVariation ((u n).toL1))
          Filter.atTop :=
    lpTotalVariation_le_liminf_of_tendstoL1 (Ω := Ω) (u := fun n ↦ (u n).toL1) (g := g) hg
  have htv_g_top : VariationalRegularization.totalVariation g < ⊤ := by
    have hB_top : (B : EReal) < ⊤ := EReal.coe_lt_top B
    exact lt_of_le_of_lt htv_g <| lt_of_le_of_lt hliminf_bound hB_top
  have hgBV : IsBV g := by
    -- The `L¹` norm is finite by construction, so the finiteness of `TV(g)` closes the BV test.
    rw [IsBV]
    exact EReal.add_lt_top (EReal.coe_ne_top ‖g‖) htv_g_top.ne
  let v : BV(Ω) := BV.ofLp g hgBV
  refine ⟨v, ?_⟩
  -- Prove convergence in the BV norm directly from the Cauchy tail estimate and the liminf
  -- bound applied to the fixed-`n` difference sequence.
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.cauchySeq_iff.1 hu (ε / 4) (by linarith) with ⟨Nε, hNε⟩
  refine ⟨Nε, fun n hn ↦ ?_⟩
  have hdiffL1 :
      Filter.Tendsto (fun m ↦ (u n - u m).toL1) Filter.atTop (nhds ((u n).toL1 - g)) := by
    simpa only [BV.toL1_sub] using (tendsto_const_nhds.sub hg)
  have htv_diff :
      VariationalRegularization.totalVariation ((u n).toL1 - g) ≤
        Filter.liminf (fun m ↦ VariationalRegularization.totalVariation ((u n - u m).toL1))
          Filter.atTop :=
    lpTotalVariation_le_liminf_of_tendstoL1 (Ω := Ω)
      (u := fun m ↦ (u n - u m).toL1) (g := (u n).toL1 - g) hdiffL1
  have htv_tail_diff :
      ∀ᶠ m in Filter.atTop,
        VariationalRegularization.totalVariation ((u n - u m).toL1) ≤
          (((ε / 4) : ℝ) : EReal) := by
    refine Filter.eventually_atTop.2 ⟨max Nε n, fun m hm ↦ ?_⟩
    have hNm : Nε ≤ m := le_trans (le_max_left _ _) hm
    have hdist : dist (u n) (u m) < ε / 4 := hNε n hn m hNm
    have hnorm : ‖u n - u m‖ < ε / 4 := by simpa [dist_eq_norm] using hdist
    exact (BV.lpTotalVariation_le_coe_norm (u n - u m)).trans (by exact_mod_cast hnorm.le)
  have hliminf_diff :
      Filter.liminf (fun m ↦ VariationalRegularization.totalVariation ((u n - u m).toL1))
        Filter.atTop ≤ (((ε / 4) : ℝ) : EReal) := by
    refine Filter.liminf_le_of_le
      (u := fun m ↦ VariationalRegularization.totalVariation ((u n - u m).toL1)) (by isBoundedDefault) ?_
    intro b hb
    rcases (hb.and htv_tail_diff).exists with ⟨m, hbm, hmtv⟩
    exact hbm.trans hmtv
  have htv_limit :
      VariationalRegularization.totalVariation ((u n).toL1 - g) ≤ (((ε / 4) : ℝ) : EReal) :=
    htv_diff.trans hliminf_diff
  have htv_limit_real :
      (VariationalRegularization.totalVariation ((u n).toL1 - g)).toReal ≤ ε / 4 := by
    have hbot :
        VariationalRegularization.totalVariation ((u n).toL1 - g) ≠ ⊥ := by
      exact ne_of_gt (EReal.bot_lt_zero.trans_le (totalVariation_nonneg ((u n).toL1 - g)))
    exact EReal.toReal_le_toReal htv_limit hbot (EReal.coe_ne_top (ε / 4))
  have hnorm_tail_diff :
      ∀ᶠ m in Filter.atTop, ‖(u n - u m).toL1‖ ≤ ε / 4 := by
    refine Filter.eventually_atTop.2 ⟨max Nε n, fun m hm ↦ ?_⟩
    have hNm : Nε ≤ m := le_trans (le_max_left _ _) hm
    have hdist : dist (u n) (u m) < ε / 4 := hNε n hn m hNm
    have hnorm : ‖u n - u m‖ < ε / 4 := by simpa [dist_eq_norm] using hdist
    exact (BV.normToL1_le (u n - u m)).trans hnorm.le
  have hnorm_limit :
      ‖(u n).toL1 - g‖ ≤ ε / 4 := by
    have hnorm_tendsto :
        Filter.Tendsto (fun m ↦ ‖(u n - u m).toL1‖) Filter.atTop
          (nhds ‖(u n).toL1 - g‖) :=
      (continuous_norm.tendsto _).comp hdiffL1
    exact isClosed_Iic.mem_of_tendsto hnorm_tendsto hnorm_tail_diff
  have hv_toL1 : v.toL1 = g := BV.ofLp_toL1 g hgBV
  have hnorm_v :
      ‖u n - v‖ =
        ‖(u n).toL1 - v.toL1‖ +
          (VariationalRegularization.totalVariation ((u n).toL1 - v.toL1)).toReal := by
    simpa only [BV.toL1_sub] using BV.norm_eq_normToL1_add_lpTotalVariation (u n - v)
  calc
    dist (u n) v = ‖u n - v‖ := dist_eq_norm _ _
    _ = ‖(u n).toL1 - v.toL1‖ +
        (VariationalRegularization.totalVariation ((u n).toL1 - v.toL1)).toReal := hnorm_v
    _ = ‖(u n).toL1 - g‖ + (VariationalRegularization.totalVariation ((u n).toL1 - g)).toReal := by
      rw [hv_toL1]
    _ ≤ ε / 4 + ε / 4 := add_le_add hnorm_limit htv_limit_real
    _ < ε := by linarith

/-- The bounded-variation space `BV(Ω)` is a Banach space for the sum of the
`L¹(Ω)` norm and distributional total variation. -/
instance instCompleteSpace : CompleteSpace (BV(Ω)) :=
  completeSpace

end VariationalRegularization.BV
