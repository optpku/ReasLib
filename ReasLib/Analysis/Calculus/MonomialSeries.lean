/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.WellFoundedSet
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounded derivatives of generalized monomial series

For an absolutely convergent series of real powers at radius `R`, exponents
equal to zero or at least one allow termwise differentiation with a uniform
derivative bound on each interval `(0, r)` with `r < R`. The smaller radius
absorbs the exponent factor in the derivative and supplies a summable
majorant.

A well-founded set of nonnegative exponents admits a single positive integer
ramification `t ↦ t^k` that makes every positive exponent at least one.
The same bound then applies on smaller intervals inside the transformed
radius `R^(1/k)`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- One positive integer ramification sends every positive
exponent of a well-founded support to an exponent at least one. -/
lemma exists_ramification_order {support : Set ℝ} (hSupport : support.IsWF) :
    ∃ order : ℕ, 0 < order ∧ ∀ a ∈ support, 0 < a → 1 ≤ (order : ℝ) * a := by
  -- Only the least positive exponent matters; zeros are unaffected by ramification.
  let active := support ∩ Set.Ioi 0
  by_cases h : active.Nonempty
  · have hWF : active.IsWF := hSupport.mono Set.inter_subset_left
    have hMin : 0 < hWF.min h := (hWF.min_mem h).2
    obtain ⟨order, hOrder⟩ := exists_nat_gt (hWF.min h)⁻¹
    have hOrderPos : 0 < (order : ℝ) := (inv_pos.mpr hMin).trans hOrder
    refine ⟨order, Nat.cast_pos.mp hOrderPos, fun a ha haPos ↦ ?_⟩
    have hStart : 1 ≤ (order : ℝ) * hWF.min h := by
      rw [← div_le_iff₀ hMin, one_div]
      exact hOrder.le
    exact hStart.trans (mul_le_mul_of_nonneg_left (hWF.min_le h ⟨ha, haPos⟩) hOrderPos.le)
  · exact ⟨1, Nat.one_pos, fun a ha haPos ↦ (h ⟨a, ha, haPos⟩).elim⟩

/-- The derivative of a monomial of order at least one
on a shrunken interval is bounded by its value at the larger radius times a
constant independent of the order. -/
private lemma monomial_derivative_le_radius_power {x r R a : ℝ} (hx : 0 < x)
    (hxr : x ≤ r) (hrR : r < R) (ha : 1 ≤ a) :
    a * x ^ (a - 1) ≤ (r * (-log (r / R)))⁻¹ * R ^ a := by
  have hr := hx.trans_le hxr
  have hR := hr.trans hrR
  let L := -log (r / R)
  have hL : 0 < L := neg_pos.mpr (log_neg (div_pos hr hR) ((div_lt_one hR).mpr hrR))
  -- The decrease in radius absorbs the factor `a` in the derivative.
  have hExp : L * a ≤ exp (L * a) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hRatio : (r / R) ^ a = (exp (L * a))⁻¹ := by
    rw [rpow_def_of_pos (div_pos hr hR), ← exp_neg]
    congr 1
    dsimp [L]
    ring
  have hDecay : (r ^ a / R ^ a) * (L * a) ≤ 1 := by
    rw [← div_rpow hr.le hR.le, hRatio, ← div_eq_inv_mul, div_le_one (exp_pos _)]
    exact hExp
  have hScaled : r ^ a * (L * a) ≤ R ^ a := by
    rwa [div_mul_eq_mul_div, div_le_one (rpow_pos_of_pos hR a)] at hDecay
  calc
    a * x ^ (a - 1) ≤ a * r ^ (a - 1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hxr (sub_nonneg.mpr ha)) (zero_le_one.trans ha)
    _ = r ^ a * (L * a) / (r * L) := by
      rw [rpow_sub_one hr.ne']
      field_simp [hr.ne', hL.ne']
    _ ≤ _ := by
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hScaled (mul_nonneg hr.le hL.le)

/-- A generalized power slice whose nonconstant orders
are at least one has uniformly bounded derivative on every smaller interval
of positive arguments inside an absolute convergence radius. -/
lemma hasBoundedDerivAt_tsum_rpow {ι : Type*} (coeff exponent : ι → ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (he : ∀ i, exponent i = 0 ∨ 1 ≤ exponent i)
    (hSummable : Summable fun i ↦ |coeff i| * R ^ exponent i) :
    ∃ B : ℝ, ∀ x ∈ Set.Ioo 0 r, ∃ d : ℝ, ‖d‖ ≤ B ∧
      HasDerivAt (fun t ↦ ∑' i, coeff i * t ^ exponent i) d x := by
  let term := fun (i : ι) (t : ℝ) ↦ coeff i * t ^ exponent i
  let deriv := fun (i : ι) (t : ℝ) ↦ coeff i * (exponent i * t ^ (exponent i - 1))
  let bound := fun i ↦ (r * (-log (r / R)))⁻¹ * (|coeff i| * R ^ exponent i)
  have hR := hr.trans hrR
  have hB : Summable bound := hSummable.mul_left _
  have hTerm (i : ι) (x : ℝ) (hx : x ∈ Set.Ioo 0 r) :
      HasDerivAt (term i) (deriv i x) x :=
    (hasDerivAt_rpow_const (.inl hx.1.ne')).const_mul _
  -- The same summable majorant works at every point of the interval.
  have hDeriv (i : ι) (x : ℝ) (hx : x ∈ Set.Ioo 0 r) : ‖deriv i x‖ ≤ bound i := by
    have hBoundNonneg : 0 ≤ bound i := by
      dsimp [bound]
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hr.le
        (neg_nonneg.mpr (log_neg (div_pos hr hR) ((div_lt_one hR).mpr hrR)).le)))
        (mul_nonneg (abs_nonneg _) (rpow_nonneg hR.le _))
    rcases he i with h | h
    · simpa only [deriv, h, zero_mul, mul_zero, norm_zero] using hBoundNonneg
    · have hNonneg := mul_nonneg (zero_le_one.trans h) (rpow_nonneg hx.1.le (exponent i - 1))
      dsimp [deriv, bound]
      rw [abs_mul, abs_of_nonneg hNonneg]
      calc
        _ ≤ |coeff i| * ((r * (-log (r / R)))⁻¹ * R ^ exponent i) :=
          mul_le_mul_of_nonneg_left (monomial_derivative_le_radius_power hx.1 hx.2.le hrR h) (abs_nonneg _)
        _ = _ := by ring
  refine ⟨∑' i, bound i, fun x hx ↦ ⟨∑' i, deriv i x, ?_, ?_⟩⟩
  · have hAbs := hB.of_nonneg_of_le (fun i ↦ norm_nonneg (deriv i x)) (fun i ↦ hDeriv i x hx)
    exact (norm_tsum_le_tsum_norm hAbs).trans (hAbs.tsum_le_tsum (fun i ↦ hDeriv i x hx) hB)
  · have hAtX : Summable fun i ↦ term i x := by
      refine hSummable.of_norm_bounded fun i ↦ ?_
      have he' : 0 ≤ exponent i := (he i).elim (fun h ↦ h.symm.le) (zero_le_one.trans ·)
      dsimp [term]
      rw [abs_mul, abs_of_nonneg (rpow_nonneg hx.1.le _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx.1.le (hx.2.trans hrR).le he') (abs_nonneg _)
    exact hasDerivAt_tsum_of_isPreconnected hB isOpen_Ioo (convex_Ioo ..).isPreconnected
      hTerm hDeriv hx hAtX hx

/-- At a positive radius of absolute convergence, a
well-founded generalized power slice admits a ramification with uniformly
bounded derivative on every strictly smaller positive interval. -/
lemma exists_ramification_bounded_deriv {ι : Type*} (coeff exponent : ι → ℝ) {R : ℝ}
    (hR : 0 < R) (hWF : (Set.range exponent).IsWF) (he : ∀ i, 0 ≤ exponent i)
    (hSum : Summable fun i ↦ |coeff i| * R ^ exponent i) :
    ∃ order : ℕ, 0 < order ∧ ∀ r : ℝ, 0 < r → r < R ^ (order : ℝ)⁻¹ →
      ∃ B : ℝ, ∀ x ∈ Set.Ioo 0 r, ∃ d : ℝ, ‖d‖ ≤ B ∧
        HasDerivAt (fun t ↦ ∑' i, coeff i * (t ^ (order : ℝ)) ^ exponent i) d x := by
  obtain ⟨order, hOrder, hLarge⟩ := exists_ramification_order hWF
  refine ⟨order, hOrder, fun r hr hrR ↦ ?_⟩
  let e := fun i ↦ (order : ℝ) * exponent i
  have hOrder' : (order : ℝ) ≠ 0 := (Nat.cast_pos.mpr hOrder).ne'
  -- The root of the convergence radius preserves the weighted absolute series.
  have hSum' : Summable fun i ↦ |coeff i| * (R ^ (order : ℝ)⁻¹) ^ e i := by
    refine hSum.congr fun i ↦ ?_
    dsimp only [e]
    rw [← rpow_mul hR.le, ← mul_assoc, inv_mul_cancel₀ hOrder', one_mul]
  have he' (i : ι) : e i = 0 ∨ 1 ≤ e i := by
    rcases (he i).eq_or_lt with hZero | hPos
    · exact Or.inl (by simp only [e, ← hZero, mul_zero])
    · exact Or.inr (hLarge _ (Set.mem_range_self i) hPos)
  obtain ⟨B, hB⟩ := hasBoundedDerivAt_tsum_rpow coeff e hr hrR he' hSum'
  refine ⟨B, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hDeriv⟩ := hB x hx
  refine ⟨d, hd, hDeriv.congr_of_eventuallyEq ?_⟩
  -- Near a positive argument, the power composition is the ramified monomial.
  filter_upwards [Ioi_mem_nhds hx.1] with t ht
  exact tsum_congr fun i ↦ congrArg (coeff i * ·) (rpow_mul (le_of_lt ht) _ _).symm

end Real
