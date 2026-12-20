/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarInequalities
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Defs

/-!
# Affine polar moments in the classical Sendov reduction

An affine real majorant bounds products of complex polar-factor norms on the unit
interval. Its first four moments are strictly below one for parameters in `(0, 1)`,
ruling out a polar product integral of at least one in degrees two through five.
-/

public section

namespace Sendov.Classical

open MeasureTheory

/-! ### The scalar chord and its moments -/

/-- The affine function `a + (1 - a²)t` of `t`. When `0 ≤ a ≤ 1` and `t ≥ 0`, it
bounds `‖a + t(1-a²)v‖` for `v` in the closed unit disk. -/
@[expose] noncomputable def polarMajorant (a t : ℝ) : ℝ := a + (1 - a ^ 2) * t

/-- The `m`-th moment of the affine polar majorant over the unit interval, `∫₀¹ (a + (1-a²)t)^m dt`. -/
@[expose] noncomputable def polarMoment (m : ℕ) (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, polarMajorant a t ^ m

/-- The affine polar majorant is nonnegative for `0 ≤ a ≤ 1` and `t ≥ 0`. -/
lemma polarMajorant_nonneg {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) : 0 ≤ polarMajorant a t := by
  have hb : (0 : ℝ) ≤ 1 - a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1 + a by positivity)]
  simp only [polarMajorant]
  positivity

/-- For every real `a` and natural `m`, the `m`-th power of the affine polar majorant
is continuous in `t`. -/
lemma continuous_polarMajorant_pow (a : ℝ) (m : ℕ) : Continuous fun t : ℝ => polarMajorant a t ^ m := by
  simp only [polarMajorant]
  fun_prop

/-! ### The branch point, bounded factor by factor -/

/-- For `0 ≤ a ≤ 1`, `t ≥ 0`, and `‖v‖ ≤ 1`, the affine polar majorant
bounds the norm of `a + t(1-a²)v`. -/
lemma norm_le_polarMajorant {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) {v : ℂ}
    (hv : ‖v‖ ≤ 1) : ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖ ≤ polarMajorant a t := by
  have hb : (0 : ℝ) ≤ 1 - a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1 + a by positivity)]
  have hcast : (a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v
      = ((a : ℝ) : ℂ) + ((t * (1 - a ^ 2) : ℝ) : ℂ) * v := by push_cast; ring
  rw [hcast]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha0, abs_of_nonneg (mul_nonneg ht0 hb)]
  simp only [polarMajorant]
  have hmul := mul_le_mul_of_nonneg_left hv (mul_nonneg ht0 hb)
  nlinarith only [hmul]

/-- For `0 ≤ a ≤ 1` and `t ≥ 0`, the product of polar-factor norms over a multiset
of closed-unit-disk entries is bounded by the majorant raised to the multiset cardinality. -/
lemma prod_norm_le_polarMajorant_pow {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) :
    ∀ (q : Multiset ℂ), (∀ v ∈ q, ‖v‖ ≤ 1) →
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod
        ≤ polarMajorant a t ^ q.card := by
  intro q hq
  let factorNorm : ContinuousMap ℂ ℝ :=
    ⟨fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖, by fun_prop⟩
  exact Multiset.prod_map_le_pow_card (R := ℝ) (f := factorNorm) (r := polarMajorant a t) (t := q)
    (fun v _ => norm_nonneg ((a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v))
    (fun v hv => norm_le_polarMajorant ha0 ha1 ht0 (hq v hv))

/-- For `0 ≤ a ≤ 1` and a multiset of `n - 1` closed-unit-disk entries, a polar product
integral of at least one forces the `(n - 1)`-st affine polar moment to be at least one. -/
theorem one_le_polarMoment {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {q : Multiset ℂ} (hqcard : q.card = n - 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hstar : 1 ≤ ∫ t in (0 : ℝ)..1,
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod) :
    1 ≤ polarMoment (n - 1) a := by
  refine hstar.trans ?_
  rw [polarMoment]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_prod_norm a q).intervalIntegrable _ _)
    ((continuous_polarMajorant_pow a (n - 1)).intervalIntegrable _ _) ?_
  intro u hu
  have h := prod_norm_le_polarMajorant_pow ha0 ha1 hu.1 q hq1
  rwa [hqcard] at h

/-! ### The fourth moment -/

/-- The expanded fourth moment of the affine polar majorant for every real `a`. The
polynomial antiderivative requires no division by the slope `1 - a²`. -/
lemma polarMoment_four (a : ℝ) :
    polarMoment 4 a = a ^ 4 + 2 * a ^ 3 * (1 - a ^ 2) + 2 * a ^ 2 * (1 - a ^ 2) ^ 2
      + a * (1 - a ^ 2) ^ 3 + (1 - a ^ 2) ^ 4 / 5 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ =>
      a ^ 4 * s + 2 * a ^ 3 * (1 - a ^ 2) * s ^ 2 + 2 * a ^ 2 * (1 - a ^ 2) ^ 2 * s ^ 3
        + a * (1 - a ^ 2) ^ 3 * s ^ 4 + (1 - a ^ 2) ^ 4 / 5 * s ^ 5) (polarMajorant a t ^ 4) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => a ^ 4 * s) (a ^ 4 * 1) t :=
      (hasDerivAt_id' (x := t)).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => 2 * a ^ 3 * (1 - a ^ 2) * s ^ 2)
        (2 * a ^ 3 * (1 - a ^ 2) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 * a ^ 3 * (1 - a ^ 2))
    have h3 : HasDerivAt (fun s : ℝ => 2 * a ^ 2 * (1 - a ^ 2) ^ 2 * s ^ 3)
        (2 * a ^ 2 * (1 - a ^ 2) ^ 2 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (2 * a ^ 2 * (1 - a ^ 2) ^ 2)
    have h4 : HasDerivAt (fun s : ℝ => a * (1 - a ^ 2) ^ 3 * s ^ 4)
        (a * (1 - a ^ 2) ^ 3 * (4 * t ^ 3)) t := by
      simpa using (hasDerivAt_pow 4 t).const_mul (a * (1 - a ^ 2) ^ 3)
    have h5 : HasDerivAt (fun s : ℝ => (1 - a ^ 2) ^ 4 / 5 * s ^ 5)
        ((1 - a ^ 2) ^ 4 / 5 * (5 * t ^ 4)) t := by
      simpa using (hasDerivAt_pow 5 t).const_mul ((1 - a ^ 2) ^ 4 / 5)
    have hval : polarMajorant a t ^ 4 = a ^ 4 * 1 + 2 * a ^ 3 * (1 - a ^ 2) * (2 * t)
        + 2 * a ^ 2 * (1 - a ^ 2) ^ 2 * (3 * t ^ 2) + a * (1 - a ^ 2) ^ 3 * (4 * t ^ 3)
        + (1 - a ^ 2) ^ 4 / 5 * (5 * t ^ 4) := by
      simp only [polarMajorant]
      ring
    rw [hval]
    exact ((((h1.add h2).add h3).add h4).add h5)
  rw [polarMoment, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((continuous_polarMajorant_pow a 4).intervalIntegrable _ _)]
  norm_num

/-- For every real `a`, the gap between one and the fourth affine polar moment factors
as a quartic times `(1 - a)^3 (1 + a) / 5`. -/
lemma one_sub_polarMoment_four (a : ℝ) :
    1 - polarMoment 4 a = ((1 - a) ^ 3 * (1 + a) / 5) * (a ^ 4 - 3 * a ^ 3 + 3 * a + 4) := by
  rw [polarMoment_four]
  ring

private lemma polarMoment_gap_quartic_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < a ^ 4 - 3 * a ^ 3 + 3 * a + 4 := by
  have hfactor : a ^ 4 - 3 * a ^ 3 + 3 * a + 4
      = 2 + 3 * a + (1 - a) * (2 + 2 * a + a ^ 2 * (2 - a)) := by ring
  have h1 : (0 : ℝ) < 1 - a := by linarith
  have h2 : (0 : ℝ) < 2 - a := by linarith
  rw [hfactor]
  positivity

private lemma polarMoment_four_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : polarMoment 4 a < 1 := by
  have haux := polarMoment_gap_quartic_pos ha0 ha1
  have h1 : (0 : ℝ) < 1 - a := by linarith
  have h2 : (0 : ℝ) < 1 + a := by linarith
  rw [← sub_pos, one_sub_polarMoment_four]
  positivity

/-! ### Dominating exponents one through four by the fourth -/

/-- For `x ≥ 0` and `1 ≤ m ≤ 4`, weighted AM–GM bounds `x^m` by
`1 - m/4 + (m/4)x⁴`. For the first three exponents the gap factors using a square,
and for the fourth it is zero. -/
private lemma pow_le_quartic_average {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm0 : 1 ≤ m) (hm4 : m ≤ 4) :
    x ^ m ≤ 1 - (m : ℝ) / 4 + (m : ℝ) / 4 * x ^ 4 := by
  interval_cases m
  · -- `m = 1`:  `X⁴ - 4X + 3 = (X-1)²(X² + 2X + 3)`
    have hpos : (0 : ℝ) ≤ x ^ 2 + 2 * x + 3 := by positivity
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) hpos]
  · -- `m = 2`:  `X⁴ - 2X² + 1 = (X² - 1)²`
    norm_num
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  · -- `m = 3`:  `3X⁴ - 4X³ + 1 = (X-1)²(3X² + 2X + 1)`
    have hpos : (0 : ℝ) ≤ 3 * x ^ 2 + 2 * x + 1 := by positivity
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) hpos]
  · -- `m = 4`: equality
    norm_num

/-- For `0 < a < 1` and `1 ≤ m ≤ 4`, the `m`-th affine polar moment is strictly below one. -/
theorem polarMoment_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {m : ℕ} (hm0 : 1 ≤ m) (hm4 : m ≤ 4) :
    polarMoment m a < 1 := by
  have hcont4 := continuous_polarMajorant_pow a 4
  have hcontm := continuous_polarMajorant_pow a m
  have hmaj : Continuous fun t : ℝ => 1 - (m : ℝ) / 4 + (m : ℝ) / 4 * polarMajorant a t ^ 4 :=
    continuous_const.add (continuous_const.mul hcont4)
  have hint : (∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / 4 + (m : ℝ) / 4 * polarMajorant a t ^ 4))
      = 1 - (m : ℝ) / 4 + (m : ℝ) / 4 * polarMoment 4 a := by
    have hmul : Continuous (fun t : ℝ => (m : ℝ) / 4 * polarMajorant a t ^ 4) :=
      continuous_const.mul hcont4
    rw [intervalIntegral.integral_add intervalIntegrable_const (hmul.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, polarMoment]
    simp
  have hle : polarMoment m a ≤ 1 - (m : ℝ) / 4 + (m : ℝ) / 4 * polarMoment 4 a := by
    rw [polarMoment, ← hint]
    refine intervalIntegral.integral_mono_on (by norm_num) (hcontm.intervalIntegrable _ _)
      (hmaj.intervalIntegrable _ _) ?_
    intro u hu
    exact pow_le_quartic_average (polarMajorant_nonneg (le_of_lt ha0) (le_of_lt ha1) hu.1) hm0 hm4
  have h4 := polarMoment_four_lt_one ha0 ha1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hscaled := mul_lt_mul_of_pos_left h4 (div_pos hmpos (by norm_num : (0 : ℝ) < 4))
  linarith only [hle, hscaled]

/-! ### The contradiction -/

/-- For `2 ≤ n ≤ 5`, `0 < a < 1`, and a multiset of `n - 1` closed-unit-disk entries,
the integral of the product of polar-factor norms over `[0, 1]` cannot be at least one. -/
theorem low_degree_contradiction {n : ℕ} (hn : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {q : Multiset ℂ}
    (hqcard : q.card = n - 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hstar : 1 ≤ ∫ t in (0 : ℝ)..1,
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod) :
    False := by
  have h1 := one_le_polarMoment (n := n) (le_of_lt ha0) (le_of_lt ha1) hqcard hq1 hstar
  have h2 := polarMoment_lt_one ha0 ha1 (m := n - 1) (by omega) (by omega)
  linarith

end Sendov.Classical
