/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

/-!
# Limits of exponentially weighted dilations

If a continuous real function `F` has a finite limit `L` at
positive infinity, then `exp (-x) * F (a * x)` is integrable on the
positive half-line for every nonnegative scale `a`. As the scales
`n + 1` tend to infinity, dominated convergence gives convergence
of the weighted integrals to `L`, since the exponential weight
has integral one.
-/

public section

open Set Filter Real
open scoped BigOperators

/-- If a continuous real function has a finite limit at `+∞`, then `exp (-x) * F (a * x)` is integrable on the positive half-line for every nonnegative scale `a`. -/
lemma MeasureTheory.integrableOn_exp_mul_comp_of_tendsto
    (F : ℝ → ℝ) (hFcont : Continuous F) {L : ℝ} (hL : Tendsto F atTop (nhds L))
    (a : ℝ) (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * F (a * x)) (Set.Ioi (0 : ℝ)) := by
  have hnear : ∀ᶠ x : ℝ in atTop, |F x - L| < 1 := by
    simpa [Real.dist_eq] using hL.eventually (Metric.ball_mem_nhds L zero_lt_one)
  rcases (eventually_atTop.1 hnear) with ⟨N, hN⟩
  let N0 : ℝ := max N 0
  have hN0_nonneg : 0 ≤ N0 := by simp [N0]
  have hN_le_N0 : N ≤ N0 := by simp [N0]
  obtain ⟨C0, hC0⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) N0)).exists_bound_of_continuousOn
      (hFcont.continuousOn)
  let M : ℝ := max C0 (|L| + 1)
  have hF_bound_nonneg : ∀ y : ℝ, 0 ≤ y → |F y| ≤ M := by
    intro y hy
    by_cases hyN0 : y ≤ N0
    · have hyIcc : y ∈ Set.Icc (0 : ℝ) N0 := ⟨hy, hyN0⟩
      have hC0y : ‖F y‖ ≤ C0 := hC0 y hyIcc
      have : |F y| ≤ C0 := by simpa [Real.norm_eq_abs] using hC0y
      exact this.trans (le_max_left _ _)
    · have hyN : N ≤ y := le_trans hN_le_N0 (le_of_not_ge hyN0)
      have hNy : |F y - L| < 1 := hN y hyN
      have htri : |F y| ≤ |F y - L| + |L| := by
        have := norm_add_le (F y - L) L
        simpa [Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have htail : |F y| ≤ |L| + 1 := by linarith
      exact htail.trans (le_max_right _ _)
  have hExpInt : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
    simpa [mul_comm] using (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)
  have hbound_int : MeasureTheory.IntegrableOn (fun x : ℝ => M * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    simpa only [MeasureTheory.IntegrableOn] using hExpInt.const_mul M
  have hcontFn : Continuous (fun x : ℝ => Real.exp (-x) * F (a * x)) := by
    refine (Real.continuous_exp.comp (continuous_id.neg)).mul ?_
    exact hFcont.comp (continuous_const.mul continuous_id)
  refine hbound_int.mono' hcontFn.aestronglyMeasurable ?_
  refine MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume) measurableSet_Ioi ?_
  intro x hx
  have hx_nonneg : 0 ≤ x := le_of_lt hx
  have harg_nonneg : 0 ≤ a * x := mul_nonneg ha hx_nonneg
  have hFbx : |F (a * x)| ≤ M := hF_bound_nonneg (a * x) harg_nonneg
  have hexp_nonneg : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
  have hmul : |Real.exp (-x) * F (a * x)| ≤ M * Real.exp (-x) := by
    calc
      |Real.exp (-x) * F (a * x)|
          = Real.exp (-x) * |F (a * x)| := by
              simp [abs_mul, abs_of_nonneg hexp_nonneg]
      _ ≤ Real.exp (-x) * M := by gcongr
      _ = M * Real.exp (-x) := by ring
  simpa [Real.norm_eq_abs] using hmul

/-- If a continuous real function `F` tends to `L` at `+∞`, its exponentially weighted averages with dilations `((n : ℝ) + 1)` tend to `L`. -/
lemma MeasureTheory.tendsto_integral_exp_mul_dilate (F : ℝ → ℝ) (L : ℝ)
    (hFcont : Continuous F) (hL : Tendsto F atTop (nhds L)) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
      atTop (nhds L) := by
  have hnear : ∀ᶠ x : ℝ in atTop, |F x - L| < 1 := by
    simpa [Real.dist_eq] using hL.eventually (Metric.ball_mem_nhds L zero_lt_one)
  rcases (eventually_atTop.1 hnear) with ⟨N, hN⟩
  let N0 : ℝ := max N 0
  have hN0_nonneg : 0 ≤ N0 := by simp [N0]
  have hN_le_N0 : N ≤ N0 := by simp [N0]
  obtain ⟨C0, hC0⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) N0)).exists_bound_of_continuousOn
      (hFcont.continuousOn)
  let M : ℝ := max C0 (|L| + 1)
  have hF_bound_nonneg : ∀ y : ℝ, 0 ≤ y → |F y| ≤ M := by
    intro y hy
    by_cases hyN0 : y ≤ N0
    · have hyIcc : y ∈ Set.Icc (0 : ℝ) N0 := ⟨hy, hyN0⟩
      have hC0y : ‖F y‖ ≤ C0 := hC0 y hyIcc
      have : |F y| ≤ C0 := by simpa [Real.norm_eq_abs] using hC0y
      exact this.trans (le_max_left _ _)
    · have hyN : N ≤ y := le_trans hN_le_N0 (le_of_not_ge hyN0)
      have hNy : |F y - L| < 1 := hN y hyN
      have htri : |F y| ≤ |F y - L| + |L| := by
        have := norm_add_le (F y - L) L
        simpa [Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have htail : |F y| ≤ |L| + 1 := by linarith
      exact htail.trans (le_max_right _ _)
  have hbound_int : MeasureTheory.IntegrableOn (fun x : ℝ => M * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    have hExpInt : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) :=
      by simpa [mul_comm] using (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)
    simpa only [MeasureTheory.IntegrableOn] using hExpInt.const_mul M
  have hDom :
      Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
        atTop (nhds (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * L)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n x => Real.exp (-x) * F (((n : ℝ) + 1) * x))
      (f := fun x => Real.exp (-x) * L)
      (bound := fun x => M * Real.exp (-x)) ?meas ?boundInt ?bound ?lim
    · intro n
      have hcontFn :
          Continuous (fun x : ℝ => Real.exp (-x) * F (((n : ℝ) + 1) * x)) := by
        refine (Real.continuous_exp.comp (continuous_id.neg)).mul ?_
        exact hFcont.comp (continuous_const.mul continuous_id)
      exact hcontFn.aestronglyMeasurable
    · exact hbound_int
    · intro n
      refine MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume) measurableSet_Ioi ?_
      intro x hx
      have hx_nonneg : 0 ≤ x := le_of_lt hx
      have harg_nonneg : 0 ≤ (((n : ℝ) + 1) * x) := by positivity
      have hFbx : |F (((n : ℝ) + 1) * x)| ≤ M := hF_bound_nonneg (((n : ℝ) + 1) * x) harg_nonneg
      have hexp_nonneg : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
      have hmul : |Real.exp (-x) * F (((n : ℝ) + 1) * x)| ≤ M * Real.exp (-x) := by
        calc
          |Real.exp (-x) * F (((n : ℝ) + 1) * x)|
              = Real.exp (-x) * |F (((n : ℝ) + 1) * x)| := by
                  simp [abs_mul, abs_of_nonneg hexp_nonneg]
          _ ≤ Real.exp (-x) * M := by gcongr
          _ = M * Real.exp (-x) := by ring
      simpa [Real.norm_eq_abs] using hmul
    · refine MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume) measurableSet_Ioi ?_
      intro x hx
      have hx_pos : 0 < x := hx
      have hNatMul : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atTop := by
        exact tendsto_natCast_atTop_atTop.atTop_mul_const hx_pos
      have hShift : Tendsto (fun n : ℕ => (n : ℝ) * x + x) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop x hNatMul
      have hx_tend : Tendsto (fun n : ℕ => (((n : ℝ) + 1) * x)) atTop atTop := by
        have hEq : (fun n : ℕ => (((n : ℝ) + 1) * x)) = (fun n : ℕ => (n : ℝ) * x + x) := by
          funext n
          ring
        exact hShift.congr' (Filter.EventuallyEq.of_eq hEq.symm)
      have hFtend : Tendsto (fun n : ℕ => F ((((n : ℝ) + 1) * x))) atTop (nhds L) :=
        hL.comp hx_tend
      exact (tendsto_const_nhds.mul hFtend)
  have hIntL : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * L) = L := by
    have hExpOne : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x)) = 1 := by
      simpa using integral_exp_neg_Ioi_zero
    calc
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * L
          = (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x)) * L := by
              simpa using (MeasureTheory.integral_mul_const (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
                (r := L) (f := fun x : ℝ => Real.exp (-x)))
      _ = L := by simpa [hExpOne]
  simpa [hIntL] using hDom
