/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MellinTransform.Mean
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.InvLog

/-!
# Logarithmic partial sums and real Dirichlet series

An expansion with a log-log main term at infinity determines the
finite part of the Dirichlet series at zero. This Abelian statement
requires no continuation of the series to the boundary.

-/

@[expose] public section

open MeasureTheory Filter Asymptotics Finset
open scoped Topology

namespace Real

/-- Partial summation for a nonnegative real Dirichlet series, including
the integrability needed for subsequent termwise subtractions. -/
theorem tsum_div_rpow_eq_mul_integral {f : ℕ → ℝ} {r s : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hf : ∀ n, 0 ≤ f n) (hr : 0 ≤ r) (hs : r < s) :
    IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-s - 1)) (Set.Ioi 1) ∧
    ∑' n : ℕ, f n / (n : ℝ) ^ s =
      s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-s - 1) := by
  have hpos := hr.trans_lt hs
  constructor
  · have hloc : LocallyIntegrableOn
        (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-s - 1)) (Set.Ici 1) := by
      conv => arg 1; ext t; rw [mul_comm]
      apply locallyIntegrableOn_mul_sum_Icc f zero_le_one
      apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ici
      intro t ht
      have := zero_lt_one.trans_le (Set.mem_Ici.mp ht)
      exact (Real.continuousAt_rpow_const _ _ (.inl this.ne')).continuousWithinAt
    have hg : (fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k) =O[atTop] fun t ↦ t ^ r :=
      (hO.comp_tendsto tendsto_nat_floor_atTop).trans
        (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
    exact (hloc.integrableOn_of_isBigO_atTop
      (hg.mul_atTop_rpow_of_isBigO_rpow r (-s - 1) (r - s - 1)
        (isBigO_refl _ _) (by linarith))
      (integrableAtFilter_rpow_atTop_iff.mpr (by linarith))).mono_set Set.Ioi_subset_Ici_self
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_mul, ← integral_complex_ofReal]
  refine Eq.trans ?_ ((LSeries_eq_mul_integral_of_nonneg f hr (s := s) hs hO hf).trans ?_)
  · refine tsum_congr fun n ↦ ?_
    rw [LSeries.term_def, Complex.ofReal_div, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast]
    split
    · subst n
      simp [hpos.ne']
    rfl
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_cpow (zero_le_one.trans ht.le)]
  push_cast
  rw [neg_add]
  ring_nf

/-- The logarithmic singularity of a Dirichlet series and its finite part
from the constant term of a double-logarithmic summatory formula. -/
theorem tendsto_tsum_div_rpow_add_log {f : ℕ → ℝ} {A c : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun t : ℝ ↦ (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - A * log (log t)) atTop (𝓝 c)) :
    Tendsto (fun s : ℝ ↦ (∑' n : ℕ, f n / (n : ℝ) ^ s) + A * log s)
      (𝓝[>] 0) (𝓝 (c - A * eulerMascheroniConstant)) := by
  have hO (r : ℝ) (hr : 0 < r) :
      (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
    have hl : (fun t ↦ log (log t)) =O[atTop] fun t : ℝ ↦ t ^ r :=
      (isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).isBigO.trans
        (isLittleO_log_rpow_atTop hr).isBigO
    have h₁ := (h.isBigO_one ℝ).trans (one_isLittleO_log_log.isBigO.trans hl)
    simpa [Function.comp_def] using
      (h₁.add (hl.const_mul_left A)).comp_tendsto tendsto_natCast_atTop_atTop
  have hformula (s : ℝ) (hs : 0 < s) :=
    tsum_div_rpow_eq_mul_integral (hO (s / 2) (half_pos hs)) hf
      (half_pos hs).le (half_lt_self hs)
  have hlog (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t : ℝ ↦ A * log (log t) * t ^ (-s - 1)) (Set.Ioi 1) := by
    simp_rw [mul_assoc]
    simpa only [IntegrableOn, neg_add, sub_eq_add_neg] using
      (integrableOn_log_log_mul_rpow (show 1 < s + 1 by linarith)).const_mul A
  have hi : ∀ s : ℝ, 0 < s → IntegrableOn
      (fun t ↦ ((∑ n ∈ Icc 1 ⌊t⌋₊, f n) - A * log (log t)) * t ^ (-s - 1))
        (Set.Ioi 1) := by
    intro s hs
    simp_rw [sub_mul]
    exact (hformula s hs).1.sub (hlog s hs)
  refine ((mellinTail.tendsto_mul_integral h hi).sub_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have he := eulerMascheroniConstant_eq_neg_integral_log_log (show 1 < s + 1 by linarith)
  rw [add_sub_cancel_right, neg_add, ← sub_eq_add_neg] at he
  simp_rw [sub_mul]
  rw [integral_sub (hformula s hs).1 (hlog s hs), (hformula s hs).2, he]
  simp_rw [mul_assoc A, integral_const_mul A]
  ring_nf

end Real
