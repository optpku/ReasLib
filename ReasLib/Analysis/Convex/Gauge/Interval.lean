/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The gauge of a real interval

For a closed interval [a, b] with a < 0 < b, its Minkowski gauge is r / b
for r ≥ 0 and r / a for r < 0. Both endpoints have gauge one, and positive
homogeneity gives the formula on the two rays. The shifted unit interval
in the scalar split construction is a specialization.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.3.3.
-/

public section

/-- The Minkowski gauge of a closed real interval with endpoints `a < 0 < b` is `r / b`
on the nonnegative ray and `r / a` on the negative ray. -/
theorem gauge_Icc_eq_piecewise {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    gauge (Set.Icc a b) = fun r ↦ if 0 ≤ r then r / b else r / a := by
  have hab : a ≤ b := ha.le.trans hb.le
  have hconvex : Convex ℝ (Set.Icc a b) := convex_Icc a b
  have hzero : (0 : ℝ) ∈ interior (Set.Icc a b) := by
    rw [interior_Icc]
    exact ⟨ha, hb⟩
  have hnhds : Set.Icc a b ∈ nhds (0 : ℝ) :=
    mem_interior_iff_mem_nhds.mp hzero
  have hright : gauge (Set.Icc a b) b = 1 := by
    apply le_antisymm (gauge_le_one_of_mem (Set.mem_Icc.mpr ⟨hab, le_rfl⟩))
    apply le_of_not_gt
    intro hlt
    have hmem := (gauge_lt_one_iff_mem_interior hconvex hnhds).mp hlt
    rw [interior_Icc] at hmem
    exact (lt_irrefl b) hmem.2
  have hleft : gauge (Set.Icc a b) a = 1 := by
    apply le_antisymm (gauge_le_one_of_mem (Set.mem_Icc.mpr ⟨le_rfl, hab⟩))
    apply le_of_not_gt
    intro hlt
    have hmem := (gauge_lt_one_iff_mem_interior hconvex hnhds).mp hlt
    rw [interior_Icc] at hmem
    exact (lt_irrefl a) hmem.1
  funext r
  by_cases hr : 0 ≤ r
  · have hscale : 0 ≤ r / b := div_nonneg hr hb.le
    have hr_eq : (r / b) • b = r := div_mul_cancel₀ r hb.ne'
    rw [ite_eq_left hr]
    calc
      gauge (Set.Icc a b) r = gauge (Set.Icc a b) ((r / b) • b) := congrArg _ hr_eq.symm
      _ = r / b := by rw [gauge_smul_of_nonneg hscale b, hright, smul_eq_mul, mul_one]
  · have hscale : 0 ≤ r / a := div_nonneg_of_nonpos (le_of_not_ge hr) ha.le
    have hr_eq : (r / a) • a = r := div_mul_cancel₀ r ha.ne
    rw [ite_eq_right hr]
    calc
      gauge (Set.Icc a b) r = gauge (Set.Icc a b) ((r / a) • a) := congrArg _ hr_eq.symm
      _ = r / a := by rw [gauge_smul_of_nonneg hscale a, hleft, smul_eq_mul, mul_one]
