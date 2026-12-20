/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.NumberTheory.LSeries.ZetaPartialSum
public import ReasLib.NumberTheory.LSeries.ZetaOrder
import ReasLib.Analysis.Complex.Topology

/-!
# Abel continuation of the Riemann zeta function

Identify the cutoff-independent sum in the half-plane of convergence.
Analytic continuation uses path connectedness of the punctured half-plane. A single formula handles integral and nonintegral endpoints.
-/

@[expose] public section

open Set Filter MeasureTheory Complex ZetaAbelFractKernel
open scoped Topology

namespace riemannZeta

variable {a : ℝ} {s : ℂ}

/-- On the original half-plane, let the upper endpoint tend to infinity. -/
theorem sum_eq_add_abelTerm_of_one_lt (ha : 0 < a) (hs : 1 < s.re) :
    ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) = riemannZeta s + abelTerm a s := by
  have h := (tendsto_sum_cpow_neg hs).sub (tendsto_abelTerm_zero hs)
  rw [sub_zero] at h
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  apply sub_eq_iff_eq_add.mp
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  simpa only [Nat.floor_natCast] using
    sum_sub_abelTerm_eq (show 0 < (N : ℝ) by exact_mod_cast hN) ha (zero_lt_one.trans hs) h₁

/-- Remove the pole from the right half-plane using the same local chart
argument as for a punctured manifold. Continue the cutoff-independent
expression from a neighbourhood of two. -/
theorem sum_eq_add_abelTerm (ha : 0 < a) (hs : 0 < s.re) (hne : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) = riemannZeta s + abelTerm a s := by
  let H := {z : ℂ | 0 < z.re} \ {1}
  have hc : IsPathConnected H := Complex.isPathConnected_sdiff_singleton
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
  let g (z : ℂ) := 1 - abelTerm 1 z
  have hg : AnalyticOnNhd ℂ g H := by
    intro z hz
    have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
    simp only [g, abelTerm, abelBoundary, ofReal_one, one_cpow, Int.fract_one,
      ofReal_zero, zero_mul, sub_zero]
    exact analyticAt_const.sub ((analyticAt_const.div (analyticAt_const.sub analyticAt_id) hn).add
      (analyticAt_id.mul (integral_analytic zero_lt_one z hz.1)))
  have he : riemannZeta =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with z hz
    have h := sum_eq_add_abelTerm_of_one_lt zero_lt_one (show 1 < z.re from hz)
    simpa [g] using (sub_eq_iff_eq_add.mpr h).symm
  have hz : AnalyticOnNhd ℂ riemannZeta H := analyticOn_riemannZeta.mono (sdiff_subset_compl _ _)
  have h := hz.eqOn_of_preconnected_of_eventuallyEq hg hc.isConnected.isPreconnected
    (by norm_num [H]) he (show s ∈ H from ⟨hs, hne⟩)
  rw [← sub_eq_iff_eq_add, sum_sub_abelTerm_eq ha zero_lt_one hs hne]
  simpa [g] using h.symm

/-- The regularized Abel identity works at every positive real cutoff and
extends through the pole. -/
theorem regularized_eq_abel (ha : 0 < a) (hs : 0 < s.re) :
    riemannZeta₁ s = (a : ℂ) ^ (1 - s) + (s - 1) *
      ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s)) + Int.fract a * (a : ℂ) ^ (-s) -
        s * ∫ t in Ioi a, zetaAbelFractKernel s t) := by
  by_cases hn : s = 1
  · simp [hn]
  rw [riemannZeta₁_eq_mul hn, sum_eq_add_abelTerm ha hs hn]
  unfold abelTerm abelBoundary
  have := sub_ne_zero.mpr (Ne.symm hn)
  field_simp
  ring

/-- Centering the fractional part halves the uniform bound on the
remainder. The extra boundary term vanishes exactly at half-integers. -/
theorem sum_cpow_neg_eq_centered (ha : 0 < a) (hs : 0 < s.re) (hne : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) =
      riemannZeta s + (a : ℂ) ^ (1 - s) / (1 - s) +
        (1 / 2 - ((Int.fract a : ℝ) : ℂ)) * (a : ℂ) ^ (-s) +
        s * ∫ t in Ioi a, (((Int.fract t : ℝ) : ℂ) - 1 / 2) * (t : ℂ) ^ (-(s + 1)) := by
  have h₀ : s ≠ 0 := fun e ↦ by simp [e] at hs
  have hr : (-s - 1).re < -1 := by simp; linarith
  have hi := (integrableOn_Ioi_cpow_of_lt hr ha).const_mul (1 / 2 : ℂ)
  rw [sum_eq_add_abelTerm ha hs hne, abelTerm, abelBoundary, show -(s + 1) = -s - 1 by ring]
  simp_rw [sub_mul (((Int.fract _ : ℝ) : ℂ)) (1 / 2)]
  erw [integral_sub (ZetaAbelFractKernel.integrableOn_Ioi ha hs) hi,
    integral_const_mul, integral_Ioi_cpow_of_lt hr ha, sub_add_cancel, neg_div_neg_eq]
  unfold zetaAbelFractKernel
  field_simp
  ring

/-- Explicit uniform bound for the centered remainder. -/
theorem norm_centered_integral_le (ha : 0 < a) (hs : 0 < s.re) :
    ‖∫ t in Ioi a, (((Int.fract t : ℝ) : ℂ) - 1 / 2) * (t : ℂ) ^ (-(s + 1))‖ ≤
      1 / 2 * (a ^ (-s.re) / s.re) := by
  rw [show -(s + 1) = -s - 1 by ring]
  apply mellinTail.norm_le (f := fun x ↦ ((Int.fract x : ℝ) : ℂ) - 1 / 2) ha _ hs
  intro x _
  rw [← ofReal_ofNat, ← ofReal_one, ← ofReal_div, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩

end riemannZeta
