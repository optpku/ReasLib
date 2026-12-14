import ReasLib.NumberTheory.PrimeNumberTheoremAnd.StrongPNT

open Asymptotics Filter
open scoped Chebyshev

/-- The medium-strength error bound follows from the strong prime number theorem. -/
@[blueprint
  (title := "MediumPNT")
  (statement := /--
    We have
    $$\sum_{n \leq x}\Lambda(n)=x+O(x \exp(-c(\log x)^{1/10})).$$
  -/)
  (proof := /-- Apply Theorem \ref{StrongPNT} and compare the error terms for large $x$. -/)]
theorem MediumPNT : ∃ c > 0,
    (ψ - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨c, hc, hStrong⟩ := StrongPNT
  refine ⟨c, hc, hStrong.trans (isBigO_iff.2 ⟨1, ?_⟩)⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).2 hx
  have hpow : (Real.log x) ^ ((1 : ℝ) / 10) ≤ (Real.log x) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc.le))) hx_pos.le

#print axioms MediumPNT
