/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen, Terence Tao, sendov
-/

module

public import ReasLib.MeasureTheory.Integral.Improper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.GCongr

/-!
# Improper integrals of elementary functions

The power integral test gives the convergence thresholds and values of
the integrals of `x^(-p)` at zero and at infinity. A comparison
with `3 / x²` proves convergence of an oscillatory integral. The
integral of `2 / (x² - 1)` from two to infinity equals `log 3`,
although each partial fraction has a divergent integral there.

On the real line, `1 / (1 + x²)` integrates to `π`. The sign
function has zero integrals on symmetric intervals and a divergent
improper integral on each right-hand ray starting at a negative point.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 5, Section 5.5.
-/

public section

open Set Filter Real
open scoped BigOperators

/-- The integral `∫₀¹ xˢ dx` equals `1 / (s + 1)` for `s > -1`. -/
lemma intervalIntegral.integral_rpow_zero_one {s : ℝ} (hs : -1 < s) :
    (∫ x in (0 : ℝ)..1, x ^ s) = 1 / (s + 1) := by
  rw [_root_.integral_rpow (Or.inl hs), Real.one_rpow, Real.zero_rpow (by linarith)]
  ring

/-- `x ↦ 1 / x^p` is integrable on any interval `[1, c]`. -/
lemma intervalIntegral.integrableOn_Icc_one_div_rpow (p c : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 1 / x ^ p) (Set.Icc (1 : ℝ) c) := by
  by_cases h : (1 : ℝ) ≤ c
  · have hc : 0 < c := lt_of_lt_of_le zero_lt_one h
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) c := Set.notMem_uIcc_of_lt zero_lt_one hc
    have hInt :
        IntervalIntegrable (fun x : ℝ => x ^ (-p)) MeasureTheory.volume (1 : ℝ) c := by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow (μ := MeasureTheory.volume) (a := (1 : ℝ))
          (b := c) (r := -p) (Or.inr h0))
    have hIntOn :
        MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Icc (1 : ℝ) c) := by
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) h
        (ha := by simp)).mp hInt
    have hEq : EqOn (fun x : ℝ => 1 / x ^ p) (fun x : ℝ => x ^ (-p)) (Set.Icc (1 : ℝ) c) := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      calc
        1 / x ^ p = (x ^ p)⁻¹ := by simp [one_div]
        _ = x ^ (-p) := by simpa using (Real.rpow_neg hx0 p).symm
    exact (MeasureTheory.integrableOn_congr_fun hEq measurableSet_Icc).2 hIntOn
  · have hc : c < (1 : ℝ) := lt_of_not_ge h
    have hcc : Set.Icc (1 : ℝ) c = ∅ := Set.Icc_eq_empty_of_lt hc
    simp [hcc]

/-- explicit interval integral for `x ↦ 1 / x^p` on positive bounds. -/
lemma intervalIntegral.integral_one_div_rpow {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p ≠ 1) :
    ∫ x in a..b, 1 / x ^ p = (b ^ (1 - p) - a ^ (1 - p)) / (1 - p) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := Set.notMem_uIcc_of_lt ha hb
  have hEq : EqOn (fun x : ℝ => 1 / x ^ p) (fun x : ℝ => x ^ (-p)) (Set.uIcc a b) := by
    intro x hx
    have hx0 : 0 ≤ x := by
      have hmin : 0 ≤ min a b := le_min (le_of_lt ha) (le_of_lt hb)
      have hx' : min a b ≤ x := by
        rcases Set.mem_uIcc.mp hx with hx' | hx'
        · exact (min_le_left _ _).trans hx'.1
        · exact (min_le_right _ _).trans hx'.1
      exact le_trans hmin hx'
    calc
      1 / x ^ p = (x ^ p)⁻¹ := by simp [one_div]
      _ = x ^ (-p) := by simpa using (Real.rpow_neg hx0 p).symm
  have hIntegral :
      ∫ x in a..b, 1 / x ^ p = ∫ x in a..b, x ^ (-p) := by
    simpa using (intervalIntegral.integral_congr (μ := MeasureTheory.volume) hEq)
  have hRpow :
      ∫ x in a..b, x ^ (-p) = (b ^ ((-p) + 1) - a ^ ((-p) + 1)) / ((-p) + 1) := by
    have hcond : (-1 : ℝ) < -p ∨ (-p ≠ -1 ∧ (0 : ℝ) ∉ Set.uIcc a b) := by
      right
      refine ⟨?_, h0⟩
      intro hpneg
      apply hp
      linarith [hpneg]
    simpa using (integral_rpow (a := a) (b := b) (r := -p) hcond)
  calc
    ∫ x in a..b, 1 / x ^ p = ∫ x in a..b, x ^ (-p) := hIntegral
    _ = (b ^ ((-p) + 1) - a ^ ((-p) + 1)) / ((-p) + 1) := hRpow
    _ = (b ^ (1 - p) - a ^ (1 - p)) / (1 - p) := by
      simp [sub_eq_add_neg, add_comm]

/-- The improper integral
`∫₁^∞ x^{-p}` converges to `1 / (p - 1)` for `p > 1` and diverges for
`0 < p ≤ 1`. The improper integral `∫₀^1 x^{-p}` converges to
`1 / (1 - p)` for `0 < p < 1` and diverges for `p ≥ 1`. -/
theorem ImproperIntegral.p_test (p : ℝ) :
    (p > 1 → ImproperIntegral.AtTop (fun x : ℝ => 1 / x ^ p) 1 (1 / (p - 1))) ∧
      (0 < p → p ≤ 1 → ¬ ImproperIntegral.AtTopConverges (fun x : ℝ => 1 / x ^ p) 1) ∧
      (0 < p → p < 1 →
        Tendsto (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (1 - p)))) ∧
      (p ≥ 1 → ¬ ∃ l : ℝ,
        Tendsto (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds l)) :=
by
  refine ⟨?h1, ?h2, ?h3, ?h4⟩
  · intro hp1
    refine ⟨?hInt, ?hTend⟩
    · intro c
      exact intervalIntegral.integrableOn_Icc_one_div_rpow p c
    · have hpne : p ≠ 1 := by linarith
      have hEq :
          (fun c : ℝ => ∫ x in 1..c, 1 / x ^ p) =ᶠ[atTop]
            fun c => (c ^ (1 - p) - 1) / (1 - p) := by
        refine (eventuallyEq_of_mem (Ioi_mem_atTop 0) ?_)
        intro c hc
        simpa using
          (intervalIntegral.integral_one_div_rpow (a := (1 : ℝ)) (b := c) (p := p)
            zero_lt_one hc hpne)
      have hpow : Tendsto (fun c : ℝ => c ^ (1 - p)) atTop (nhds 0) := by
        have hpos : 0 < p - 1 := by linarith
        have hpow' : Tendsto (fun c : ℝ => c ^ (-(p - 1))) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hpos
        simpa [neg_sub] using hpow'
      have hsub : Tendsto (fun c : ℝ => c ^ (1 - p) - 1) atTop (nhds (-1)) := by
        simpa using (hpow.sub tendsto_const_nhds)
      have hdiv :
          Tendsto (fun c : ℝ => (c ^ (1 - p) - 1) / (1 - p)) atTop
            (nhds (-1 / (1 - p))) :=
        hsub.div_const (1 - p)
      have hval : (-1 : ℝ) / (1 - p) = 1 / (p - 1) := by
        have hden : (1 - p) ≠ 0 := by linarith
        have hden' : (p - 1) ≠ 0 := by linarith
        field_simp [hden, hden']
        ring
      exact (by simpa [hval] using (hdiv.congr' hEq.symm))
  · intro hp0 hp_le
    by_cases h1 : p = 1
    · subst h1
      intro hconv
      rcases hconv with ⟨l, hl⟩
      have hEq :
          (fun c : ℝ => ∫ x in 1..c, 1 / x) =ᶠ[atTop] fun c => Real.log c := by
        refine (eventuallyEq_of_mem (Ioi_mem_atTop 0) ?_)
        intro c hc
        simpa using (integral_one_div_of_pos (a := (1 : ℝ)) (b := c) zero_lt_one hc)
      have hlog :
          Tendsto (fun c : ℝ => ∫ x in 1..c, 1 / x) atTop atTop :=
        (Real.tendsto_log_atTop.congr' hEq.symm)
      exact not_tendsto_nhds_of_tendsto_atTop hlog l (by simpa using hl.2)
    · have hp_lt : p < 1 := lt_of_le_of_ne hp_le h1
      intro hconv
      rcases hconv with ⟨l, hl⟩
      have hEq :
          (fun c : ℝ => ∫ x in 1..c, 1 / x ^ p) =ᶠ[atTop]
            fun c => (c ^ (1 - p) - 1) / (1 - p) := by
        refine (eventuallyEq_of_mem (Ioi_mem_atTop 0) ?_)
        intro c hc
        simpa using
          (intervalIntegral.integral_one_div_rpow (a := (1 : ℝ)) (b := c) (p := p)
            zero_lt_one hc (by linarith))
      have hpow : Tendsto (fun c : ℝ => c ^ (1 - p)) atTop atTop :=
        tendsto_rpow_atTop (by linarith : 0 < 1 - p)
      have hsub : Tendsto (fun c : ℝ => c ^ (1 - p) - 1) atTop atTop := by
        simpa [sub_eq_add_neg] using
          (tendsto_atTop_add_const_right atTop (-1) hpow)
      have hdiv : Tendsto (fun c : ℝ => (c ^ (1 - p) - 1) / (1 - p)) atTop atTop :=
        (hsub.atTop_div_const (sub_pos.mpr hp_lt))
      have hTend :
          Tendsto (fun c : ℝ => ∫ x in 1..c, 1 / x ^ p) atTop atTop :=
        hdiv.congr' hEq.symm
      exact not_tendsto_nhds_of_tendsto_atTop hTend l hl.2
  · intro hp0 hp_lt
    have hpne : p ≠ 1 := by linarith
    have hEq :
        (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun c => (1 - c ^ (1 - p)) / (1 - p) := by
      refine (eventuallyEq_of_mem
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0)) ?_)
      intro c hc
      simpa using
        (intervalIntegral.integral_one_div_rpow (a := c) (b := (1 : ℝ)) (p := p)
          hc zero_lt_one hpne)
    have hpow : Tendsto (fun c : ℝ => c ^ (1 - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hpos : 0 < 1 - p := by linarith
      have hpow' :
          Tendsto (fun c : ℝ => (c⁻¹) ^ (p - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hpow'' :
            Tendsto (fun c : ℝ => (c⁻¹) ^ (-(1 - p))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          (tendsto_rpow_neg_atTop hpos).comp
            (tendsto_inv_nhdsGT_zero :
              Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop)
        simpa [neg_sub] using hpow''
      have hEq :
          (fun c : ℝ => (c⁻¹) ^ (p - 1)) = fun c => c ^ (1 - p) := by
        funext c
        calc
          (c⁻¹) ^ (p - 1) = (c⁻¹) ^ (-(1 - p)) := by
            have hExp : p - 1 = -(1 - p) := by ring
            rw [hExp]
          _ = (c⁻¹)⁻¹ ^ (1 - p) := by
            simpa using (Real.rpow_neg_eq_inv_rpow (c⁻¹) (1 - p))
          _ = c ^ (1 - p) := by simp
      simpa [hEq] using hpow'
    have hsub :
        Tendsto (fun c : ℝ => 1 - c ^ (1 - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    have hdiv :
        Tendsto (fun c : ℝ => (1 - c ^ (1 - p)) / (1 - p)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 - 0) / (1 - p))) :=
      hsub.div_const (1 - p)
    have hlim :
        Tendsto (fun c : ℝ => (1 - c ^ (1 - p)) / (1 - p)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (1 / (1 - p))) := by
      simpa using hdiv
    exact hlim.congr' hEq.symm
  · intro hp_ge
    by_cases h1 : p = 1
    · subst h1
      intro hconv
      rcases hconv with ⟨l, hl⟩
      have hEq :
          (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            fun c => -Real.log c := by
        refine (eventuallyEq_of_mem
          (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0)) ?_)
        intro c hc
        have hlog : ∫ x in c..(1 : ℝ), 1 / x = Real.log (1 / c) := by
          simpa using (integral_one_div_of_pos (a := c) (b := (1 : ℝ)) hc zero_lt_one)
        simpa [one_div, Real.log_inv] using hlog
      have hlog :
          Tendsto (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' hEq.symm
      exact not_tendsto_nhds_of_tendsto_atTop hlog l (by simpa using hl)
    · have hp_gt : 1 < p := lt_of_le_of_ne hp_ge (Ne.symm h1)
      intro hconv
      rcases hconv with ⟨l, hl⟩
      have hEq :
          (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            fun c => (1 - c ^ (1 - p)) / (1 - p) := by
        refine (eventuallyEq_of_mem
          (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0)) ?_)
        intro c hc
        simpa using
          (intervalIntegral.integral_one_div_rpow (a := c) (b := (1 : ℝ)) (p := p)
            hc zero_lt_one (by linarith))
      have hpow :
          Tendsto (fun c : ℝ => c ^ (1 - p)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hneg : 1 - p < 0 := by linarith
        simpa using (tendsto_rpow_neg_nhdsGT_zero (y := 1 - p) hneg)
      have hsub :
          Tendsto (fun c : ℝ => c ^ (1 - p) - 1) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [sub_eq_add_neg] using
          (tendsto_atTop_add_const_right (nhdsWithin 0 (Set.Ioi 0)) (-1) hpow)
      have hdiv :
          Tendsto (fun c : ℝ => (c ^ (1 - p) - 1) / (p - 1)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (hsub.atTop_div_const (sub_pos.mpr hp_gt))
      have hrew :
          (fun c : ℝ => (1 - c ^ (1 - p)) / (1 - p)) = fun c =>
            (c ^ (1 - p) - 1) / (p - 1) := by
        funext c
        have hden : (1 - p) ≠ 0 := by linarith
        have hden' : (p - 1) ≠ 0 := by linarith
        field_simp [hden, hden']
        ring
      have hTend :
          Tendsto (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (hdiv.congr' (by simpa [hrew] using hEq.symm))
      exact not_tendsto_nhds_of_tendsto_atTop hTend l hl

/-- local integrability of the oscillatory integrand on `[a, c]` with `0 ≤ a`. -/
private lemma ImproperIntegral.integrableOn_sin_sq_over_cubic_Icc {a c : ℝ} (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => (Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1))
      (Set.Icc a c) := by
  have hcont :
      ContinuousOn (fun x : ℝ => (Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)) (Set.Icc a c) := by
    refine (ContinuousOn.div ?hnum ?hden ?hneq)
    · have hnum' : Continuous (fun x : ℝ => Real.sin (x ^ 2) * (x + 2)) := by
        continuity
      exact hnum'.continuousOn
    · have hden' : Continuous (fun x : ℝ => x ^ 3 + 1) := by
        continuity
      exact hden'.continuousOn
    · intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1
      have hx3 : 0 ≤ x ^ 3 := by exact pow_nonneg hx0 3
      have hpos : 0 < x ^ 3 + 1 := by linarith
      exact ne_of_gt hpos
  exact hcont.integrableOn_Icc

/-- tail bound for the oscillatory integrand on `[1, ∞)`. -/
private lemma ImproperIntegral.bound_sin_sq_over_cubic {x : ℝ} (hx : 1 ≤ x) :
    |(Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)| ≤ 3 / x ^ 2 := by
  have hx0 : 0 ≤ x := le_trans (show (0 : ℝ) ≤ 1 by linarith) hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx3pos : 0 < x ^ 3 := by exact pow_pos hxpos 3
  have hx3nonneg : 0 ≤ x ^ 3 := le_of_lt hx3pos
  have hdenpos : 0 < x ^ 3 + 1 := by linarith
  have hnum_nonneg : 0 ≤ x + 2 := by linarith
  have hnum_le : x + 2 ≤ 3 * x := by nlinarith
  calc
    |(Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)|
        = |Real.sin (x ^ 2) * (x + 2)| / (x ^ 3 + 1) := by
            simp [abs_div, abs_of_pos hdenpos]
    _ = |Real.sin (x ^ 2)| * |x + 2| / (x ^ 3 + 1) := by
            simp [abs_mul]
    _ ≤ 1 * |x + 2| / (x ^ 3 + 1) := by
            gcongr
            exact Real.abs_sin_le_one (x ^ 2)
    _ = |x + 2| / (x ^ 3 + 1) := by simp
    _ = (x + 2) / (x ^ 3 + 1) := by
            simp [abs_of_nonneg hnum_nonneg]
    _ ≤ (x + 2) / (x ^ 3) := by
            exact div_le_div_of_nonneg_left hnum_nonneg hx3pos (by linarith)
    _ ≤ (3 * x) / (x ^ 3) := by
            exact div_le_div_of_nonneg_right hnum_le hx3nonneg
    _ = 3 / x ^ 2 := by
            have hx0' : x ≠ 0 := by linarith
            calc
              (3 * x) / (x ^ 3) = (x * 3) / (x * x ^ 2) := by
                simp [pow_succ, mul_comm]
              _ = 3 / x ^ 2 := by
                simpa using (mul_div_mul_left (a := 3) (b := x ^ 2) (c := x) hx0')

/-- the improper integral of `3 / x^2` from `1` equals `3`. -/
private lemma ImproperIntegral.atTop_three_over_x_sq :
    ImproperIntegral.AtTop (fun x : ℝ => 3 / x ^ 2) 1 3 := by
  have hbase : ImproperIntegral.AtTop (fun x : ℝ => 1 / x ^ 2) 1 (1 : ℝ) := by
    have h : (2 : ℝ) - 1 = 1 := by norm_num
    simpa [h] using (ImproperIntegral.p_test 2).1 (by linarith)
  refine ⟨?hInt, ?hTend⟩
  · intro c
    have hInt0 :
        MeasureTheory.IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Set.Icc (1 : ℝ) c) :=
      hbase.1 c
    have hInt1 :
        MeasureTheory.IntegrableOn (fun x : ℝ => (1 / x ^ 2) * (3 : ℝ)) (Set.Icc (1 : ℝ) c) := by
      refine hInt0.mul_continuousOn (g' := fun _ : ℝ => (3 : ℝ)) ?_ ?_
      · simpa using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (3 : ℝ)) (Set.Icc (1 : ℝ) c))
      · simpa using (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) c))
    simpa [mul_comm, div_eq_mul_inv] using hInt1
  · have hTend :
        Tendsto (fun c : ℝ => 3 * ∫ x in 1..c, 1 / x ^ 2) atTop (nhds (3 * 1)) :=
      (Filter.Tendsto.const_mul 3 hbase.2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hTend

/-- The improper integral
`∫₀^∞ (sin (x^2) * (x + 2)) / (x^3 + 1)` converges, for instance by comparing
its tail to `3 / x^2` on `[1, ∞)` and using the tail test. -/
theorem ImproperIntegral.sin_sq_over_cubic_converges :
    ImproperIntegral.AtTopConverges
      (fun x : ℝ => (Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)) 0 :=
by
  let f : ℝ → ℝ := fun x => (Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)
  let g : ℝ → ℝ := fun x => 3 / x ^ 2
  have hInt0 : ∀ c > 0, MeasureTheory.IntegrableOn f (Set.Icc 0 c) := by
    intro c _
    simpa [f] using (ImproperIntegral.integrableOn_sin_sq_over_cubic_Icc (a := 0) (c := c) (ha := le_rfl))
  have hInt1 : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc 1 c) := by
    intro c
    simpa [f] using
      (ImproperIntegral.integrableOn_sin_sq_over_cubic_Icc (a := 1) (c := c) (ha := (by exact zero_le_one)))
  have hconv_g : ImproperIntegral.AtTop g 1 3 := by
    simpa [g] using ImproperIntegral.atTop_three_over_x_sq
  have hbound : ∀ x, 1 ≤ x → |f x| ≤ g x := by
    intro x hx
    simpa [f, g] using (ImproperIntegral.bound_sin_sq_over_cubic (x := x) hx)
  have hconv_f_tail : ImproperIntegral.AtTopConverges f 1 := by
    have hcomp :
        ∀ {lg : ℝ}, ImproperIntegral.AtTop g 1 lg →
          ∃ lf : ℝ, ImproperIntegral.AtTop f 1 lf ∧ |lf| ≤ lg :=
      (ImproperIntegral.comparison (a := 1) (f := f) (g := g)
        (hIntf := hInt1) (hIntg := hconv_g.1) (hbound := hbound)).1
    rcases hcomp hconv_g with ⟨lf, hlf, _⟩
    exact ⟨lf, hlf⟩
  have htail : ImproperIntegral.AtTopConverges f 0 :=
    (ImproperIntegral.tail_convergence (f := f) (a := 0) (b := 1)
      (hb := by linarith) (hInt := hInt0)).1 hconv_f_tail
  simpa [f] using htail

/-- integrate `1 / (x - 1)` on `(2, c)` via a shift. -/
private lemma ImproperIntegral.integral_one_div_sub {c : ℝ} (hc : 2 < c) :
    ∫ x in 2..c, 1 / (x - 1) = Real.log (c - 1) := by
  have hc' : 0 < c - 1 := by linarith
  have hcomp :
      ∫ x in 2..c, 1 / (x - 1) = ∫ x in (2 : ℝ) + (-1)..c + (-1), 1 / x := by
    simp [sub_eq_add_neg]
  have hcomp' :
      ∫ x in 2..c, 1 / (x - 1) = ∫ x in (1 : ℝ)..(c - 1), 1 / x := by
    have h2 : (2 : ℝ) + (-1) = 1 := by ring
    have h3 : c + (-1) = c - 1 := by ring
    simpa [h2, h3] using hcomp
  calc
    ∫ x in 2..c, 1 / (x - 1) = ∫ x in (1 : ℝ)..(c - 1), 1 / x := hcomp'
    _ = Real.log (c - 1) := by
      simpa using
        (integral_one_div_of_pos (a := (1 : ℝ)) (b := c - 1) zero_lt_one hc')

/-- integrate `1 / (x + 1)` on `(2, c)` via a shift. -/
private lemma ImproperIntegral.integral_one_div_add {c : ℝ} (hc : 2 < c) :
    ∫ x in 2..c, 1 / (x + 1) = Real.log (c + 1) - Real.log 3 := by
  have hc' : 0 < c + 1 := by linarith
  have hcomp :
      ∫ x in 2..c, 1 / (x + 1) = ∫ x in (2 : ℝ) + 1..c + 1, 1 / x := by
    simp
  have hcomp' :
      ∫ x in 2..c, 1 / (x + 1) = ∫ x in (3 : ℝ)..(c + 1), 1 / x := by
    have h2 : (2 : ℝ) + 1 = 3 := by ring
    simp [h2]
  calc
    ∫ x in 2..c, 1 / (x + 1) = ∫ x in (3 : ℝ)..(c + 1), 1 / x := hcomp'
    _ = Real.log ((c + 1) / 3) := by
      have hpos3 : 0 < (3 : ℝ) := by linarith
      simpa using (integral_one_div_of_pos (a := (3 : ℝ)) (b := c + 1) hpos3 hc')
    _ = Real.log (c + 1) - Real.log 3 := by
      have hne1 : (c + 1) ≠ 0 := by linarith
      have hne3 : (3 : ℝ) ≠ 0 := by norm_num
      simpa using (Real.log_div hne1 hne3)

/-- interval integrability of `1 / (x - 1)` on `[2, c]` for `c > 2`. -/
private lemma ImproperIntegral.intervalIntegrable_one_div_sub {c : ℝ} (hc : 2 < c) :
    IntervalIntegrable (fun x : ℝ => 1 / (x - 1)) MeasureTheory.volume 2 c := by
  have hle : (2 : ℝ) ≤ c := by linarith
  have hcont_den : ContinuousOn (fun x : ℝ => x - 1) (Set.Icc 2 c) := by
    exact continuousOn_id.sub continuousOn_const
  have hden : ∀ x ∈ Set.Icc 2 c, x - 1 ≠ 0 := by
    intro x hx
    have hxpos : 0 < x - 1 := by linarith [hx.1]
    exact ne_of_gt hxpos
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x - 1)) (Set.Icc 2 c) :=
    (continuousOn_const.div hcont_den hden)
  have hIntOn :
      MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (x - 1)) (Set.Icc 2 c) :=
    hcont.integrableOn_Icc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hle).2 hIntOn

/-- interval integrability of `1 / (x + 1)` on `[2, c]` for `c > 2`. -/
private lemma ImproperIntegral.intervalIntegrable_one_div_add {c : ℝ} (hc : 2 < c) :
    IntervalIntegrable (fun x : ℝ => 1 / (x + 1)) MeasureTheory.volume 2 c := by
  have hle : (2 : ℝ) ≤ c := by linarith
  have hcont_den : ContinuousOn (fun x : ℝ => x + 1) (Set.Icc 2 c) := by
    exact continuousOn_id.add continuousOn_const
  have hden : ∀ x ∈ Set.Icc 2 c, x + 1 ≠ 0 := by
    intro x hx
    have hxpos : 0 < x + 1 := by linarith [hx.1]
    exact ne_of_gt hxpos
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x + 1)) (Set.Icc 2 c) :=
    (continuousOn_const.div hcont_den hden)
  have hIntOn :
      MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (x + 1)) (Set.Icc 2 c) :=
    hcont.integrableOn_Icc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hle).2 hIntOn

/-- evaluate the partial fractions integral on `(2, c)`. -/
private lemma ImproperIntegral.integral_two_over_x_sq_sub_one {c : ℝ} (hc : 2 < c) :
    ∫ x in 2..c, 2 / (x ^ 2 - 1) =
      Real.log (c - 1) - Real.log (c + 1) + Real.log 3 := by
  have hEq :
      EqOn (fun x : ℝ => 2 / (x ^ 2 - 1))
        (fun x : ℝ => 1 / (x - 1) - 1 / (x + 1)) (Set.uIcc 2 c) := by
    intro x hx
    have hx' : x ∈ Set.Icc 2 c := by
      have hIcc : Set.uIcc 2 c = Set.Icc 2 c := Set.uIcc_of_le (by linarith)
      simpa [hIcc] using hx
    have hxne1 : x - 1 ≠ 0 := by
      have hxpos : 0 < x - 1 := by linarith [hx'.1]
      exact ne_of_gt hxpos
    have hxne2 : x + 1 ≠ 0 := by
      have hxpos : 0 < x + 1 := by linarith [hx'.1]
      exact ne_of_gt hxpos
    have hxden : x ^ 2 - 1 ≠ 0 := by
      have hxpos : 0 < x ^ 2 - 1 := by nlinarith [hx'.1]
      exact ne_of_gt hxpos
    field_simp [hxden, hxne1, hxne2]
    ring
  have hEqInt :
      ∫ x in 2..c, 2 / (x ^ 2 - 1) =
        ∫ x in 2..c, (1 / (x - 1) - 1 / (x + 1)) := by
    simpa using (intervalIntegral.integral_congr (μ := MeasureTheory.volume) hEq)
  have hsplit :
      ∫ x in 2..c, (1 / (x - 1) - 1 / (x + 1)) =
        (∫ x in 2..c, 1 / (x - 1)) - ∫ x in 2..c, 1 / (x + 1) := by
    simpa using
      (intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (ImproperIntegral.intervalIntegrable_one_div_sub (c := c) hc)
        (ImproperIntegral.intervalIntegrable_one_div_add (c := c) hc))
  calc
    ∫ x in 2..c, 2 / (x ^ 2 - 1) =
        ∫ x in 2..c, (1 / (x - 1) - 1 / (x + 1)) := hEqInt
    _ = (∫ x in 2..c, 1 / (x - 1)) - ∫ x in 2..c, 1 / (x + 1) := hsplit
    _ = Real.log (c - 1) - ∫ x in 2..c, 1 / (x + 1) := by
      rw [ImproperIntegral.integral_one_div_sub (c := c) hc]
    _ = Real.log (c - 1) - (Real.log (c + 1) - Real.log 3) := by
      rw [ImproperIntegral.integral_one_div_add (c := c) hc]
    _ = Real.log (c - 1) - Real.log (c + 1) + Real.log 3 := by ring

/-- `log (c - 1) - log (c + 1)` tends to `0` as `c → ∞`. -/
private lemma ImproperIntegral.tendsto_log_sub_log_zero :
    Tendsto (fun c : ℝ => Real.log (c - 1) - Real.log (c + 1)) atTop (nhds 0) := by
  have hshift : Tendsto (fun c : ℝ => c + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1 tendsto_id
  have h := (Real.tendsto_log_comp_add_sub_log (-2)).comp hshift
  refine h.congr' ?_
  refine (Filter.Eventually.of_forall ?_)
  intro c
  have h' : (c + 1) + (-2) = c - 1 := by ring
  simp [h', sub_eq_add_neg, add_comm]

/-- the shifted reciprocal integrals diverge at `∞`. -/
private lemma ImproperIntegral.divergence_shifted_one_div :
    ¬ ImproperIntegral.AtTopConverges (fun x : ℝ => 1 / (x - 1)) 2 ∧
      ¬ ImproperIntegral.AtTopConverges (fun x : ℝ => 1 / (x + 1)) 2 := by
  refine ⟨?hsub, ?hadd⟩
  · intro hconv
    rcases hconv with ⟨l, hl⟩
    have hEq :
        (fun c : ℝ => ∫ x in 2..c, 1 / (x - 1)) =ᶠ[atTop]
          fun c => Real.log (c - 1) := by
      refine (eventuallyEq_of_mem (Ioi_mem_atTop 2) ?_)
      intro c hc
      simpa using (ImproperIntegral.integral_one_div_sub (c := c) hc)
    have hshift : Tendsto (fun c : ℝ => c - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using (Filter.tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have hlog : Tendsto (fun c : ℝ => Real.log (c - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp hshift
    have hTend :
        Tendsto (fun c : ℝ => ∫ x in 2..c, 1 / (x - 1)) atTop atTop :=
      hlog.congr' hEq.symm
    exact not_tendsto_nhds_of_tendsto_atTop hTend l (by simpa using hl.2)
  · intro hconv
    rcases hconv with ⟨l, hl⟩
    have hEq :
        (fun c : ℝ => ∫ x in 2..c, 1 / (x + 1)) =ᶠ[atTop]
          fun c => Real.log (c + 1) - Real.log 3 := by
      refine (eventuallyEq_of_mem (Ioi_mem_atTop 2) ?_)
      intro c hc
      simpa using (ImproperIntegral.integral_one_div_add (c := c) hc)
    have hshift : Tendsto (fun c : ℝ => c + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_id
    have hlog : Tendsto (fun c : ℝ => Real.log (c + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp hshift
    have hlog' : Tendsto (fun c : ℝ => Real.log (c + 1) - Real.log 3) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-Real.log (3 : ℝ)) hlog)
    have hTend :
        Tendsto (fun c : ℝ => ∫ x in 2..c, 1 / (x + 1)) atTop atTop :=
      hlog'.congr' hEq.symm
    exact not_tendsto_nhds_of_tendsto_atTop hTend l (by simpa using hl.2)

/-- integrability of `2 / (x^2 - 1)` on `[2, c]`. -/
private lemma ImproperIntegral.integrableOn_two_over_x_sq_sub_one_Icc (c : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 2 / (x ^ 2 - 1)) (Set.Icc 2 c) := by
  by_cases hc : (2 : ℝ) ≤ c
  · have hcont_den : ContinuousOn (fun x : ℝ => x ^ 2 - 1) (Set.Icc 2 c) := by
      have hcont_sq : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc 2 c) := by
        exact continuousOn_id.pow 2
      exact hcont_sq.sub continuousOn_const
    have hden : ∀ x ∈ Set.Icc 2 c, x ^ 2 - 1 ≠ 0 := by
      intro x hx
      have hxpos : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
      exact ne_of_gt hxpos
    have hcont : ContinuousOn (fun x : ℝ => 2 / (x ^ 2 - 1)) (Set.Icc 2 c) :=
      (continuousOn_const.div hcont_den hden)
    exact hcont.integrableOn_Icc
  · have hcc : Set.Icc (2 : ℝ) c = ∅ := Set.Icc_eq_empty_of_lt (lt_of_not_ge hc)
    simp [hcc]

/-- The improper integral `∫₂^∞ 2 / (x^2 - 1)` converges (in
fact to `log 3`), but writing `2 / (x^2 - 1) = 1 / (x - 1) - 1 / (x + 1)` does
not allow splitting the improper integral, since both pieces diverge
separately. -/
theorem ImproperIntegral.partial_fraction_counterexample :
    ImproperIntegral.AtTop (fun x : ℝ => 2 / (x ^ 2 - 1)) 2 (Real.log (3 : ℝ)) ∧
      ¬ ImproperIntegral.AtTopConverges (fun x : ℝ => 1 / (x - 1)) 2 ∧
      ¬ ImproperIntegral.AtTopConverges (fun x : ℝ => 1 / (x + 1)) 2 :=
by
  refine ⟨?hconv, ImproperIntegral.divergence_shifted_one_div⟩
  refine ⟨?hInt, ?hTend⟩
  · intro c
    exact ImproperIntegral.integrableOn_two_over_x_sq_sub_one_Icc c
  · have hEq :
        (fun c : ℝ => ∫ x in 2..c, 2 / (x ^ 2 - 1)) =ᶠ[atTop]
          fun c => Real.log (c - 1) - Real.log (c + 1) + Real.log (3 : ℝ) := by
      refine (eventuallyEq_of_mem (Ioi_mem_atTop 2) ?_)
      intro c hc
      simpa using (ImproperIntegral.integral_two_over_x_sq_sub_one (c := c) hc)
    have hTend0 :
        Tendsto (fun c : ℝ => Real.log (c - 1) - Real.log (c + 1) + Real.log (3 : ℝ)) atTop
          (nhds (Real.log (3 : ℝ))) := by
      have hlog : Tendsto (fun c : ℝ => Real.log (c - 1) - Real.log (c + 1)) atTop (nhds 0) :=
        ImproperIntegral.tendsto_log_sub_log_zero
      have hconst :
          Tendsto (fun _ : ℝ => Real.log (3 : ℝ)) atTop (nhds (Real.log (3 : ℝ))) :=
        tendsto_const_nhds
      have hsum := hlog.add hconst
      simpa using hsum
    exact hTend0.congr' hEq.symm

/-- integrability of `x ↦ 1 / (1 + x^2)` on any closed interval. -/
private lemma ImproperIntegral.integrableOn_inv_one_plus_sq_Icc (a b : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Set.Icc a b) := by
  simpa [one_div] using (integrable_inv_one_add_sq.integrableOn (s := Set.Icc a b))

/-- interval integral of `1 / (1 + x^2)` via `arctan`. -/
private lemma ImproperIntegral.integral_inv_one_add_sq_eq_arctan (a b : ℝ) :
    (∫ x in a..b, 1 / (1 + x ^ 2)) = arctan b - arctan a := by
  simp [one_div]

/-- `arctan` difference tends to `π` on `(-∞, ∞)`. -/
private lemma ImproperIntegral.tendsto_arctan_diff_atBot_atTop :
    Tendsto (fun p : ℝ × ℝ => arctan p.2 - arctan p.1) (Filter.atBot ×ˢ Filter.atTop)
      (nhds (π : ℝ)) := by
  have htop : Tendsto arctan atTop (nhds (π / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have hbot : Tendsto arctan atBot (nhds (-(π / 2))) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot
  have hsnd :
      Tendsto (fun p : ℝ × ℝ => arctan p.2) (Filter.atBot ×ˢ Filter.atTop) (nhds (π / 2)) :=
    htop.comp tendsto_snd
  have hfst :
      Tendsto (fun p : ℝ × ℝ => arctan p.1) (Filter.atBot ×ˢ Filter.atTop)
        (nhds (-(π / 2))) :=
    hbot.comp tendsto_fst
  have hsub := hsnd.sub hfst
  have hpi : (π / 2) - (-(π / 2)) = (π : ℝ) := by ring
  simpa [hpi] using hsub

/-- The improper integral of `1 / (1 + x^2)` over the entire real
line converges and has value `π`, computed via the antiderivative `x ↦ arctan x`
and the limits at `±∞`. -/
theorem ImproperIntegral.realLine_inv_one_plus_sq :
    ImproperIntegral.RealLine (fun x : ℝ => 1 / (1 + x ^ 2)) Real.pi :=
by
  refine ⟨?hInt, ?hTend⟩
  · intro a b
    exact ImproperIntegral.integrableOn_inv_one_plus_sq_Icc a b
  · have hEq :
        (fun p : ℝ × ℝ => ∫ x in p.1..p.2, 1 / (1 + x ^ 2)) =ᶠ[Filter.atBot ×ˢ Filter.atTop]
          fun p => arctan p.2 - arctan p.1 := by
      refine Filter.Eventually.of_forall ?_
      intro p
      exact ImproperIntegral.integral_inv_one_add_sq_eq_arctan p.1 p.2
    have hTend :
        Tendsto (fun p : ℝ × ℝ => arctan p.2 - arctan p.1) (Filter.atBot ×ˢ Filter.atTop)
          (nhds (Real.pi)) := by
      simpa using ImproperIntegral.tendsto_arctan_diff_atBot_atTop
    exact hTend.congr' hEq.symm

/-- For the function `f(x) = x / |x|` with `f(0) = 0`,
integrable on every bounded interval, the improper integral over the whole
line does not converge because for any fixed `a < 0` the limit
`lim_{b → ∞} ∫_{a}^{b} f` diverges. However, the symmetric partial integrals
`∫_{-a}^{a} f` are all zero for `a > 0`, so
`lim_{a → ∞} ∫_{-a}^{a} f = 0`. -/
theorem ImproperIntegral.sign_diverges_but_symmetric_zero :
    (∀ a : ℝ, a < 0 →
      ¬ ImproperIntegral.AtTopConverges (fun x : ℝ => if x = 0 then 0 else x / |x|) a) ∧
      Tendsto (fun a : ℝ => ∫ x in (-a)..a, (if x = 0 then 0 else x / |x|)) atTop (nhds 0) :=
by
  classical
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x / |x|
  have hEq_neg :
      ∀ {a : ℝ}, a < 0 →
        f =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a 0)] fun _ => (-1 : ℝ) := by
    intro a ha
    have hmem :
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIoc a 0)), x ∈ (Set.uIoc a 0) := by
      simpa using
        (MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (s := (Set.uIoc a 0))
          (by simpa using (measurableSet_uIoc : MeasurableSet (Set.uIoc (a : ℝ) 0))))
    have hne :
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIoc a 0)), x ≠ (0 : ℝ) := by
      simpa using
        (MeasureTheory.Measure.ae_ne (MeasureTheory.volume.restrict (Set.uIoc a 0)) (0 : ℝ))
    refine (hmem.and hne).mono ?_
    intro x hx
    have hxmem : x ∈ Set.Ioc a 0 := by
      have hle : (a : ℝ) ≤ 0 := le_of_lt ha
      simpa [Set.uIoc_of_le hle] using hx.1
    have hxle : x ≤ 0 := hxmem.2
    have hxlt : x < 0 := lt_of_le_of_ne hxle hx.2
    have hxne : x ≠ 0 := hx.2
    calc
      f x = x / |x| := by simp [f, hxne]
      _ = x / (-x) := by simp [abs_of_neg hxlt]
      _ = -(x / x) := by simp [div_neg]
      _ = (-1 : ℝ) := by simp [hxne]
  have hEq_pos :
      ∀ {b : ℝ}, 0 < b → EqOn f (fun _ => (1 : ℝ)) (Set.uIoc 0 b) := by
    intro b hb x hx
    have hxmem : x ∈ Set.Ioc (0 : ℝ) b := by
      simpa [Set.uIoc_of_le (le_of_lt hb)] using hx
    have hxpos : 0 < x := hxmem.1
    calc
      f x = x / |x| := by simp [f, hxpos.ne']
      _ = x / x := by simp [abs_of_pos hxpos]
      _ = (1 : ℝ) := by simp [hxpos.ne']
  have hInt_a0 : ∀ {a : ℝ}, a < 0 → (∫ x in a..0, f x) = a := by
    intro a ha
    have hEq := hEq_neg (a := a) ha
    have hInt :
        ∫ x in a..0, f x = ∫ x in a..0, (-1 : ℝ) := by
      simpa using
        (intervalIntegral.integral_congr_ae_restrict (a := a) (b := 0)
          (μ := MeasureTheory.volume) hEq)
    calc
      ∫ x in a..0, f x = ∫ x in a..0, (-1 : ℝ) := hInt
      _ = (0 - a) * (-1 : ℝ) := by simp
      _ = a := by ring
  have hInt_0b : ∀ {b : ℝ}, 0 < b → (∫ x in 0..b, f x) = b := by
    intro b hb
    have hEq := hEq_pos (b := b) hb
    have hInt :
        ∫ x in 0..b, f x = ∫ x in 0..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x hx
      exact hEq hx
    calc
      ∫ x in 0..b, f x = ∫ x in 0..b, (1 : ℝ) := hInt
      _ = b := by simp
  have hInt_a0_int : ∀ {a : ℝ}, a < 0 → IntervalIntegrable f MeasureTheory.volume a 0 := by
    intro a ha
    have hEq := hEq_neg (a := a) ha
    have hconst :
        IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) MeasureTheory.volume a 0 :=
      intervalIntegrable_const
    exact (intervalIntegrable_congr_ae (f := f) (g := fun _ : ℝ => (-1 : ℝ)) hEq).2 hconst
  have hInt_0b_int : ∀ {b : ℝ}, 0 < b → IntervalIntegrable f MeasureTheory.volume 0 b := by
    intro b hb
    have hEq := hEq_pos (b := b) hb
    have hconst :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 b :=
      intervalIntegrable_const
    exact (intervalIntegrable_congr (f := f) (g := fun _ : ℝ => (1 : ℝ)) hEq).2 hconst
  have hlim : ∀ {a : ℝ}, a < 0 →
      Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop atTop := by
    intro a ha
    have hEq :
        (fun b : ℝ => ∫ x in a..b, f x) =ᶠ[atTop] fun b => b + a := by
      refine (eventuallyEq_of_mem (Ioi_mem_atTop 0) ?_)
      intro b hb
      have hsplit :=
        intervalIntegral.integral_add_adjacent_intervals
          (hInt_a0_int (a := a) ha) (hInt_0b_int (b := b) hb)
      calc
        ∫ x in a..b, f x = (∫ x in a..0, f x) + ∫ x in 0..b, f x := hsplit.symm
        _ = a + b := by
          simp [hInt_a0 (a := a) ha, hInt_0b (b := b) hb]
        _ = b + a := by ac_rfl
    have hTend : Tendsto (fun b : ℝ => b + a) atTop atTop := Filter.tendsto_atTop_add_const_right atTop a tendsto_id
    exact hTend.congr' hEq.symm
  refine ⟨?hdiv, ?hsymm⟩
  · intro a ha hconv
    rcases hconv with ⟨l, hl⟩
    have hTend := hlim (a := a) ha
    exact not_tendsto_nhds_of_tendsto_atTop hTend l (by simpa using hl.2)
  · have hEq :
        (fun a : ℝ => ∫ x in (-a)..a, f x) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      refine (eventuallyEq_of_mem (Ioi_mem_atTop 0) ?_)
      intro a ha
      have ha' : 0 < a := by simpa using ha
      have hInt1 := hInt_a0 (a := -a) (by linarith [ha'])
      have hInt2 := hInt_0b (b := a) ha
      have hsplit :=
        intervalIntegral.integral_add_adjacent_intervals
          (hInt_a0_int (a := -a) (by linarith [ha'])) (hInt_0b_int (b := a) ha)
      calc
        ∫ x in (-a)..a, f x = (∫ x in (-a)..0, f x) + ∫ x in 0..a, f x := hsplit.symm
        _ = (-a) + a := by
          simp [hInt1, hInt2]
        _ = (0 : ℝ) := by ring
    have hTend : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds
    exact hTend.congr' hEq.symm
