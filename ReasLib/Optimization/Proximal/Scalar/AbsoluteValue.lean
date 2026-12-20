/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Proximal mapping of the absolute-value penalty

For `lam ≥ 0`, the proximal mapping of `u ↦ lam * |u|` is the singleton
given by soft thresholding at `lam`. The proof compares the proximal
objective to the corresponding candidate on each of the three branches
`x < -lam`, `-lam ≤ x ≤ lam`, and `lam < x`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

/-- The scalar penalty `x ↦ λ |x|`. -/
def absolute_value_penalty (lam : ℝ) : ℝ → EReal :=
  Real.toEReal ∘ fun x ↦ lam * |x|

/-- Evaluating the absolute-value penalty gives the scalar value `λ |x|`. -/
@[simp] theorem absolute_value_penalty_apply (lam x : ℝ) :
    absolute_value_penalty lam x = ((lam * |x| : ℝ) : EReal) :=
  rfl

/-- When `λ < x`, the absolute-value proximal objective difference from `x - λ` equals `(u - (x - λ))²/2 + λ (|u| - u)`. -/
theorem absolute_value_penalty_objective_gap_pos
    (lam x u : ℝ) (hx : lam < x) :
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |x - lam| + (1 / 2 : ℝ) * ((x - lam) - x) ^ 2) =
      (1 / 2 : ℝ) * (u - (x - lam)) ^ 2 + lam * (|u| - u) := by
  -- The positive branch makes the candidate `x - λ` nonnegative, so its absolute value unwraps.
  have hpos : 0 < x - lam := by
    linarith
  rw [abs_of_pos hpos]
  ring

/-- The absolute-value proximal objective difference from zero equals `u²/2 + λ |u| - x u`. -/
theorem absolute_value_penalty_objective_gap_mid (lam x u : ℝ) :
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |(0 : ℝ)| + (1 / 2 : ℝ) * ((0 : ℝ) - x) ^ 2) =
      (1 / 2 : ℝ) * u ^ 2 + lam * |u| - x * u := by
  -- Expanding the square at the origin gives the exact middle-branch objective gap.
  simp
  ring

/-- When `x < -λ`, the absolute-value proximal objective difference from `x + λ` equals `(u - (x + λ))²/2 + λ (|u| + u)`. -/
theorem absolute_value_penalty_objective_gap_neg
    (lam x u : ℝ) (hx : x < -lam) :
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |x + lam| + (1 / 2 : ℝ) * ((x + lam) - x) ^ 2) =
      (1 / 2 : ℝ) * (u - (x + lam)) ^ 2 + lam * (|u| + u) := by
  -- The negative branch makes the candidate `x + λ` nonpositive, so its absolute value unwraps.
  have hneg : x + lam < 0 := by
    linarith
  rw [abs_of_neg hneg]
  ring

/-- For a nonnegative coefficient λ, the proximal mapping of `λ |u|` is the singleton containing the soft threshold of x. -/
theorem prox_absolute_value_penalty_eq_singleton_soft_thresholding
    (lam : ℝ) (hlam : 0 ≤ lam) (x : ℝ) :
    prox[absolute_value_penalty lam] x = {soft_thresholding lam x} := by
  let c := soft_thresholding lam x
  have hc_value :
      proximal_objective (absolute_value_penalty lam) x c =
        (((lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2 : ℝ)) : EReal) := by
    -- The absolute-value penalty is finite everywhere, so the proximal objective is a real value.
    simp [proximal_objective_apply, absolute_value_penalty_apply]
  have hc_mem : c ∈ prox[absolute_value_penalty lam] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro u
    have hu_value :
        proximal_objective (absolute_value_penalty lam) x u =
          (((lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 : ℝ)) : EReal) := by
      simp [proximal_objective_apply, absolute_value_penalty_apply]
    by_cases hx_pos : lam < x
    · have hc_eq : c = x - lam := by
        -- On the positive branch, soft thresholding subtracts `λ`.
        rw [show c = soft_thresholding lam x by rfl, soft_thresholding_eq_piecewise hlam x]
        simp [le_of_lt hx_pos]
      have hextra_nonneg : 0 ≤ lam * (|u| - u) := by
        have habs_sub : 0 ≤ |u| - u := sub_nonneg.mpr (le_abs_self u)
        nlinarith
      have hsub :
          0 ≤ lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
              (lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2) := by
        rw [hc_eq]
        rw [absolute_value_penalty_objective_gap_pos lam x u hx_pos]
        nlinarith
      have hmain :
          lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2 ≤
            lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 := by
        linarith
      rw [hc_value, hu_value]
      exact_mod_cast hmain
    · by_cases hx_neg : x < -lam
      · have hc_eq : c = x + lam := by
          -- On the negative branch, soft thresholding adds `λ`.
          rw [show c = soft_thresholding lam x by rfl, soft_thresholding_eq_piecewise hlam x]
          have hnot_le : ¬ lam ≤ x := by
            linarith
          have habs_not_lt : ¬ |x| < lam := by
            have hge : lam ≤ |x| := by
              calc
                lam ≤ -x := by linarith
                _ = |x| := by rw [abs_of_neg (by linarith)]
            exact not_lt_of_ge hge
          simp [hnot_le, habs_not_lt]
        have hextra_nonneg : 0 ≤ lam * (|u| + u) := by
          have habs_add : 0 ≤ |u| + u := by
            nlinarith [neg_le_abs u]
          nlinarith
        have hsub :
            0 ≤ lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
                (lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2) := by
          rw [hc_eq]
          rw [absolute_value_penalty_objective_gap_neg lam x u hx_neg]
          nlinarith
        have hmain :
            lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2 ≤
              lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 := by
          linarith
        rw [hc_value, hu_value]
        exact_mod_cast hmain
      · have hmid : |x| ≤ lam := by
          rw [abs_le]
          constructor
          · linarith
          · linarith
        have hc_eq : c = 0 := by
          -- In the middle regime, the positive-part factor vanishes, so the threshold is zero.
          simp [c, posPart_of_nonpos (sub_nonpos.mpr hmid)]
        have hxy_le : x * u ≤ lam * |u| := by
          calc
            x * u ≤ |x * u| := le_abs_self (x * u)
            _ = |x| * |u| := by rw [abs_mul]
            _ ≤ lam * |u| := mul_le_mul_of_nonneg_right hmid (abs_nonneg u)
        have hterm_nonneg : 0 ≤ lam * |u| - x * u := by
          nlinarith
        have hsub :
            0 ≤ lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
                (lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2) := by
          rw [hc_eq]
          rw [absolute_value_penalty_objective_gap_mid lam x u]
          nlinarith [sq_nonneg u, hterm_nonneg]
        have hmain :
            lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2 ≤
              lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 := by
          linarith
        rw [hc_value, hu_value]
        exact_mod_cast hmain
  refine Set.eq_singleton_iff_unique_mem.2 ?_
  constructor
  · exact hc_mem
  · intro y hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hc_mem
    have hy_le :
        proximal_objective (absolute_value_penalty lam) x y ≤
          proximal_objective (absolute_value_penalty lam) x c := hy c
    have hc_le :
        proximal_objective (absolute_value_penalty lam) x c ≤
          proximal_objective (absolute_value_penalty lam) x y := hc_mem y
    have hy_value :
        proximal_objective (absolute_value_penalty lam) x y =
          (((lam * |y| + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ)) : EReal) := by
      simp [proximal_objective_apply, absolute_value_penalty_apply]
    have hcy :
        (lam * |y| + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ) =
          lam * |c| + (1 / 2 : ℝ) * (c - x) ^ 2 := by
      rw [hy_value, hc_value] at hy_le hc_le
      exact_mod_cast le_antisymm hy_le hc_le
    by_cases hx_pos : lam < x
    · have hc_eq : c = x - lam := by
        -- The unique positive-branch minimizer is the shifted point `x - λ`.
        rw [show c = soft_thresholding lam x by rfl, soft_thresholding_eq_piecewise hlam x]
        simp [le_of_lt hx_pos]
      have hextra_nonneg : 0 ≤ lam * (|y| - y) := by
        have habs_sub : 0 ≤ |y| - y := sub_nonneg.mpr (le_abs_self y)
        nlinarith
      have hsum_zero :
          (1 / 2 : ℝ) * (y - (x - lam)) ^ 2 + lam * (|y| - y) = 0 := by
        rw [hc_eq] at hcy
        rw [← absolute_value_penalty_objective_gap_pos lam x y hx_pos, hcy]
        ring
      have hsqhalf : (1 / 2 : ℝ) * (y - (x - lam)) ^ 2 = 0 := by
        nlinarith [hsum_zero, hextra_nonneg]
      have hsquare : (y - (x - lam)) ^ 2 = 0 := by
        nlinarith [hsqhalf]
      have hy_eq : y = x - lam := by
        nlinarith [hsquare]
      exact hy_eq.trans hc_eq.symm
    · by_cases hx_neg : x < -lam
      · have hc_eq : c = x + lam := by
          -- The unique negative-branch minimizer is the shifted point `x + λ`.
          rw [show c = soft_thresholding lam x by rfl, soft_thresholding_eq_piecewise hlam x]
          have hnot_le : ¬ lam ≤ x := by
            linarith
          have habs_not_lt : ¬ |x| < lam := by
            have hge : lam ≤ |x| := by
              calc
                lam ≤ -x := by linarith
                _ = |x| := by rw [abs_of_neg (by linarith)]
            exact not_lt_of_ge hge
          simp [hnot_le, habs_not_lt]
        have hextra_nonneg : 0 ≤ lam * (|y| + y) := by
          have habs_add : 0 ≤ |y| + y := by
            nlinarith [neg_le_abs y]
          nlinarith
        have hsum_zero :
            (1 / 2 : ℝ) * (y - (x + lam)) ^ 2 + lam * (|y| + y) = 0 := by
          rw [hc_eq] at hcy
          rw [← absolute_value_penalty_objective_gap_neg lam x y hx_neg, hcy]
          ring
        have hsqhalf : (1 / 2 : ℝ) * (y - (x + lam)) ^ 2 = 0 := by
          nlinarith [hsum_zero, hextra_nonneg]
        have hsquare : (y - (x + lam)) ^ 2 = 0 := by
          nlinarith [hsqhalf]
        have hy_eq : y = x + lam := by
          nlinarith [hsquare]
        exact hy_eq.trans hc_eq.symm
      · have hmid : |x| ≤ lam := by
          rw [abs_le]
          constructor
          · linarith
          · linarith
        have hc_eq : c = 0 := by
          -- Inside the threshold window, the unique minimizer is the origin.
          simp [c, posPart_of_nonpos (sub_nonpos.mpr hmid)]
        have hxy_le : x * y ≤ lam * |y| := by
          calc
            x * y ≤ |x * y| := le_abs_self (x * y)
            _ = |x| * |y| := by rw [abs_mul]
            _ ≤ lam * |y| := mul_le_mul_of_nonneg_right hmid (abs_nonneg y)
        have hterm_nonneg : 0 ≤ lam * |y| - x * y := by
          nlinarith
        have hsum_zero :
            (1 / 2 : ℝ) * y ^ 2 + lam * |y| - x * y = 0 := by
          rw [hc_eq] at hcy
          rw [← absolute_value_penalty_objective_gap_mid lam x y, hcy]
          ring
        have hsqhalf : (1 / 2 : ℝ) * y ^ 2 = 0 := by
          nlinarith [hsum_zero, hterm_nonneg]
        have hsquare : y ^ 2 = 0 := by
          nlinarith [hsqhalf]
        have hy_eq : y = 0 := sq_eq_zero_iff.mp hsquare
        exact hy_eq.trans hc_eq.symm
