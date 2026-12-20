/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import LeanCert.Analysis.HadamardSupport.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import LeanCert.Analysis.HadamardSupport.Analysis.SpecialFunctions.Log.ExpGrowth

/-!
# Counting nonzero points with multiplicity

Use one finite support on a closed ball both for Jensen's logarithmic
count and for ordinary weighted counts. The center is treated separately
in the logarithmic count.
-/

@[expose] public section
noncomputable section

open Function MeromorphicOn Metric Real Set

namespace Function.locallyFinsuppWithin

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : locallyFinsupp E ℤ} {R : ℝ}

/-- The nonzero support in a ball. -/
def supportBall₀ (D : locallyFinsupp E ℤ) (R : ℝ) : Finset E := by
  classical
  exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset.filter
    (· ≠ 0)

theorem mem_supportBall₀ {z : E} :
    z ∈ supportBall₀ D R ↔ z ≠ 0 ∧ ‖z‖ ≤ |R| ∧ D z ≠ 0 := by
  simp only [supportBall₀, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun h ↦ ⟨h.2, norm_le_abs_of_mem_toClosedBall_support h.1,
    mem_support_of_mem_toClosedBall_support h.1⟩, fun h ↦ ?_⟩
  exact ⟨mem_toClosedBall_support_of_mem_support_of_norm_le_abs h.2.2 h.2.1, h.1⟩

theorem sum_supportBall₀ (D : locallyFinsupp E ℤ) (R : ℝ) :
    ∑ z ∈ supportBall₀ D R, (D z : ℝ) = massClosedBall₀ D R := rfl

theorem logCounting_eq_sum (D : locallyFinsupp E ℤ) (R : ℝ) :
    logCounting D R = (∑ z ∈ supportBall₀ D R, (D z : ℝ) * log (R / ‖z‖)) +
      D 0 * log R := by
  classical
  have hs : Function.support (fun z ↦ (toClosedBall R D z : ℝ) * log (R * ‖z‖⁻¹)) ⊆
      (supportBall₀ D R : Set E) := by
    intro z hz
    rw [Function.mem_support] at hz
    have hd : z ∈ (toClosedBall R D).support := by
      intro he
      exact hz (by simp [he])
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hd, by
      rintro rfl; simp at hz⟩
  change (∑ᶠ z, (toClosedBall R D z : ℝ) * log (R * ‖z‖⁻¹)) + _ = _
  rw [finsum_eq_sum_of_support_subset _ hs]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [toClosedBall_eval_eq_of_norm_le_abs (mem_supportBall₀.mp hz).2.1, div_eq_mul_inv]

/-- Dilation by a factor greater than one supplies a uniform logarithmic
weight on the inner ball. -/
theorem log_mul_massClosedBall₀_le_logCounting (hd : 0 ≤ D)
    (hR : 1 ≤ R) {a : ℝ} (ha : 1 ≤ a) :
    log a * massClosedBall₀ D R ≤ logCounting D (a * R) := by
  have hr : 1 ≤ a * R := one_le_mul_of_one_le_of_one_le ha hR
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hp' : 0 < a * R := zero_lt_one.trans_le hr
  have hd' (z : E) : 0 ≤ (D z : ℝ) := by exact_mod_cast hd z
  rw [logCounting_eq_sum, ← sum_supportBall₀, Finset.mul_sum]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (hd' _) (log_nonneg hr))
  have hn {z : E} (hz : z ∈ supportBall₀ D R) : ‖z‖ ≤ R :=
    (mem_supportBall₀.mp hz).2.1.trans_eq (abs_of_pos hp)
  refine le_trans (b := ∑ z ∈ supportBall₀ D R, (D z : ℝ) * log (a * R / ‖z‖))
    (Finset.sum_le_sum fun z hz ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le ha)
      ((le_div_iff₀ (norm_pos_iff.mpr (mem_supportBall₀.mp hz).1)).mpr
        (mul_le_mul_of_nonneg_left (hn hz) (by linarith)))) (hd' _)
  · intro z hz
    obtain ⟨hz₀, _, hdz⟩ := mem_supportBall₀.mp hz
    exact mem_supportBall₀.mpr ⟨hz₀,
      (hn hz).trans ((le_mul_of_one_le_left hp.le ha).trans (le_abs_self _)), hdz⟩
  intro z hz _
  obtain ⟨hz₀, h, _⟩ := mem_supportBall₀.mp hz
  exact mul_nonneg (hd' z) (log_nonneg ((one_le_div (norm_pos_iff.mpr hz₀)).mpr
    (h.trans_eq (abs_of_pos hp'))))

theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {g : ℝ → ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z, log (1 + ‖f z‖) ≤ g ‖z‖) (hR : 0 < R) :
    logCounting (divisor f univ) R ≤ g |R| + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hm : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  rw [logCounting_divisor_eq_circleAverage_sub_const hm hR.ne', sub_eq_add_neg]
  refine add_le_add (circleAverage_mono_on_of_le_circle
    (MeromorphicOn.circleIntegrable_log_norm (fun z _ ↦ hm z)) ?_) (neg_le_abs _)
  intro z hz
  rw [← show ‖z‖ = |R| by simpa only [mem_sphere, dist_zero_right] using hz]
  exact (Real.log_norm_le_log_one_add_norm _).trans (hC z)

theorem massClosedBall₀_divisor_le_of_log_growth {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ g ‖z‖) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
      ≤ (g |2 * R| + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  apply (le_div_iff₀' (Real.log_pos one_lt_two)).mpr
  exact (log_mul_massClosedBall₀_le_logCounting
    (D := divisor f (Set.univ : Set ℂ))
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR one_le_two).trans
    (logCounting_divisor_le_of_log_growth hf hC (by linarith))

end Function.locallyFinsuppWithin
