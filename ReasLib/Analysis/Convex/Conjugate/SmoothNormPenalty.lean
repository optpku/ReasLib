/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SmoothNormPenalty
public import ReasLib.Analysis.Convex.Conjugate.Restricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fenchel conjugate of the smooth norm penalty

For a positive parameter β, the penalty √(‖x‖² + β²) has Fenchel conjugate
−β √(1 − ‖y‖²) on the closed unit ball and value +∞ outside it. The conjugate
formula uses an explicit maximizer in the open unit ball and a limiting
argument on the unit sphere. The penalty itself is recovered as an attained
supremum of the dual payoff over the closed unit ball.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

noncomputable section

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a positive parameter, the dual term at any vector in the closed unit ball
is bounded above by the smooth norm penalty. -/
theorem dual_term_le_smooth_norm_penalty
    (β : ℝ) (hβ : 0 < β) (x y : E) (hy : ‖y‖ ≤ 1) :
    inner ℝ x y + β * Real.sqrt (1 - ‖y‖ ^ 2) ≤ smooth_norm_penalty β x := by
  have hy_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
  have hy' : 0 ≤ 1 - ‖y‖ ^ 2 := by
    nlinarith
  have hsq :
      (‖x‖ * ‖y‖ + β * Real.sqrt (1 - ‖y‖ ^ 2)) ^ 2 ≤ ‖x‖ ^ 2 + β ^ 2 := by
    -- This is the two-dimensional Cauchy-Schwarz inequality after squaring.
    have hunit : ‖y‖ ^ 2 + Real.sqrt (1 - ‖y‖ ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt hy']
      ring
    calc
      _ ≤ (‖x‖ * ‖y‖ + β * Real.sqrt (1 - ‖y‖ ^ 2)) ^ 2 +
          (‖x‖ * Real.sqrt (1 - ‖y‖ ^ 2) - β * ‖y‖) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (‖x‖ ^ 2 + β ^ 2) * (‖y‖ ^ 2 + Real.sqrt (1 - ‖y‖ ^ 2) ^ 2) := by
        ring
      _ = _ := by rw [hunit, mul_one]
  have hbound :
      ‖x‖ * ‖y‖ + β * Real.sqrt (1 - ‖y‖ ^ 2) ≤ Real.sqrt (‖x‖ ^ 2 + β ^ 2) := by
    -- Both sides are nonnegative, so square comparison is enough.
    have hsq' :
        (‖x‖ * ‖y‖ + β * Real.sqrt (1 - ‖y‖ ^ 2)) ^ 2
          ≤ (Real.sqrt (‖x‖ ^ 2 + β ^ 2)) ^ 2 := by
      simpa [Real.sq_sqrt (show 0 ≤ ‖x‖ ^ 2 + β ^ 2 by positivity)] using hsq
    refine (sq_le_sq₀ ?_ (Real.sqrt_nonneg _)).1 ?_
    · positivity
    · exact hsq'
  -- First bound the inner product by Cauchy-Schwarz, then apply the scalar estimate.
  calc
    inner ℝ x y + β * Real.sqrt (1 - ‖y‖ ^ 2)
      ≤ ‖x‖ * ‖y‖ + β * Real.sqrt (1 - ‖y‖ ^ 2) :=
        add_le_add_left (real_inner_le_norm x y) _
    _ ≤ Real.sqrt (‖x‖ ^ 2 + β ^ 2) := hbound
    _ = smooth_norm_penalty β x := by rw [smooth_norm_penalty_apply]

/-- For a positive parameter, scaling `x` by the inverse of its smooth norm penalty gives a vector
in the closed unit ball whose dual term equals the penalty at `x`. -/
theorem smooth_norm_penalty_dual_witness_attains
    (β : ℝ) (hβ : 0 < β) (x : E) :
    let y0 : E := (smooth_norm_penalty β x)⁻¹ • x
    y0 ∈ Metric.closedBall (0 : E) 1 ∧
      inner ℝ x y0 + β * Real.sqrt (1 - ‖y0‖ ^ 2) = smooth_norm_penalty β x := by
  let s := smooth_norm_penalty β x
  let y0 : E := s⁻¹ • x
  have hs_pos : 0 < s := by
    -- The denominator is strictly positive because `β > 0`.
    exact smooth_norm_penalty_pos β hβ x
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = ‖x‖ ^ 2 + β ^ 2 := by
    exact smooth_norm_penalty_sq β x
  have hy0_norm : ‖y0‖ = ‖x‖ / s := by
    -- The witness is a positive scalar multiple of `x`.
    change ‖s⁻¹ • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), div_eq_inv_mul]
  have hy0_mem : y0 ∈ Metric.closedBall (0 : E) 1 := by
    -- Membership reduces to `‖x‖ ≤ smooth_norm_penalty β x`.
    rw [mem_closedBall_zero_iff, hy0_norm]
    rw [div_le_one₀ hs_pos]
    exact norm_le_smooth_norm_penalty β x
  have hy0_sq : ‖y0‖ ^ 2 = ‖x‖ ^ 2 / s ^ 2 := by
    rw [hy0_norm, div_pow]
  have hradicand :
      1 - ‖y0‖ ^ 2 = β ^ 2 / s ^ 2 := by
    refine (eq_div_iff_mul_eq (pow_ne_zero 2 hs_ne)).2 ?_
    rw [hy0_sq, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hs_ne), hs_sq]
    ring
  have hsqrt :
      Real.sqrt (1 - ‖y0‖ ^ 2) = β / s := by
    have hβs_nonneg : 0 ≤ β / s := div_nonneg hβ.le hs_pos.le
    -- Rewrite the radicand as the square of `β / s`.
    rw [hradicand, ← div_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg hβs_nonneg]
  have hinner :
      inner ℝ x y0 = ‖x‖ ^ 2 / s := by
    -- Expanding the inner product isolates the scalar factor `s⁻¹`.
    calc
      inner ℝ x y0 = inner ℝ x (s⁻¹ • x) := by rfl
      _ = s⁻¹ * inner ℝ x x := by rw [real_inner_smul_right]
      _ = s⁻¹ * ‖x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = ‖x‖ ^ 2 / s := by rw [div_eq_inv_mul]
  change y0 ∈ Metric.closedBall (0 : E) 1 ∧
    inner ℝ x y0 + β * Real.sqrt (1 - ‖y0‖ ^ 2) = s
  refine ⟨hy0_mem, ?_⟩
  -- The witness value collapses to the penalty at `x`.
  calc
    inner ℝ x y0 + β * Real.sqrt (1 - ‖y0‖ ^ 2)
      = ‖x‖ ^ 2 / s + β * (β / s) := by rw [hinner, hsqrt]
    _ = (‖x‖ ^ 2 + β ^ 2) / s := by ring
    _ = s ^ 2 / s := by rw [hs_sq]
    _ = s := by rw [pow_two, mul_div_cancel_left₀ s hs_ne]

/-- For a positive parameter and `‖y‖ < 1`, the vector `(β / √(1 - ‖y‖ ^ 2)) • y` attains
the conjugate integrand value `(-β) * √(1 - ‖y‖ ^ 2)`. -/
theorem smooth_norm_penalty_conjugate_interior_witness
    (β : ℝ) (hβ : 0 < β) (y : E) (hy : ‖y‖ < 1) :
    let x0 : E := (β / Real.sqrt (1 - ‖y‖ ^ 2)) • y
    inner ℝ x0 y - smooth_norm_penalty β x0 = (-β) * Real.sqrt (1 - ‖y‖ ^ 2) := by
  let c := Real.sqrt (1 - ‖y‖ ^ 2)
  let x0 : E := (β / c) • y
  have hy_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
  have hc_pos : 0 < c := by
    -- Strict interior points give a positive square-root denominator.
    apply Real.sqrt_pos.2
    nlinarith
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hnormsq : c ^ 2 = 1 - ‖y‖ ^ 2 := by
    exact Real.sq_sqrt (show 0 ≤ 1 - ‖y‖ ^ 2 by nlinarith)
  have hx0_norm : ‖x0‖ = (β / c) * ‖y‖ := by
    -- The scaling factor is positive, so absolute values disappear.
    change ‖(β / c) • y‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ.le hc_pos.le)]
  have hsmooth_sq :
      (smooth_norm_penalty β x0) ^ 2 = (β / c) ^ 2 := by
    -- Squaring reduces the identity to a rational expression in `‖y‖` and `c`.
    rw [smooth_norm_penalty_sq, hx0_norm, mul_pow, div_pow]
    have hc_sq_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
    apply (eq_div_iff_mul_eq hc_sq_ne).2
    calc
      (β ^ 2 / c ^ 2 * ‖y‖ ^ 2 + β ^ 2) * c ^ 2
          = (β ^ 2 / c ^ 2 * c ^ 2) * ‖y‖ ^ 2 + β ^ 2 * c ^ 2 := by ring
      _ = β ^ 2 := by rw [div_mul_cancel₀ _ hc_sq_ne, hnormsq]; ring
  have hsmooth :
      smooth_norm_penalty β x0 = β / c := by
    -- Both sides are positive, so equality follows from equality of squares.
    exact (sq_eq_sq₀ (smooth_norm_penalty_pos β hβ x0).le
      (div_nonneg hβ.le hc_pos.le)).1 hsmooth_sq
  have hinner :
      inner ℝ x0 y = (β / c) * ‖y‖ ^ 2 := by
    -- Evaluating the inner product isolates the same scalar factor.
    calc
      inner ℝ x0 y = inner ℝ ((β / c) • y) y := by rfl
      _ = (β / c) * inner ℝ y y := by rw [real_inner_smul_left]
      _ = (β / c) * ‖y‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  change inner ℝ x0 y - smooth_norm_penalty β x0 = (-β) * c
  calc
    inner ℝ x0 y - smooth_norm_penalty β x0
        = (β / c) * ‖y‖ ^ 2 - β / c := by rw [hinner, hsmooth]
    _ = (β / c) * (‖y‖ ^ 2 - 1) := by ring
    _ = (β / c) * (-(c ^ 2)) := by rw [hnormsq]; ring
    _ = (-β) * c := by
      calc
        _ = -(β / c * c) * c := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hc_ne]

/-- For a positive parameter and `‖y‖ = 1`, the conjugate integrand along the ray through `y`
exceeds every negative real threshold. -/
theorem exists_lt_inner_sub_smooth_norm_penalty_of_norm_eq_one
    (β : ℝ) (hβ : 0 < β) (y : E) (hy : ‖y‖ = 1) :
    ∀ M : ℝ, M < 0 → ∃ x : E,
      M < inner ℝ x y - smooth_norm_penalty β x := by
  have _ := hβ
  intro M hM
  let t : ℝ := max 0 (β ^ 2 / (-2 * M)) + 1
  have hMneg : 0 < -2 * M := by
    nlinarith
  have htbound : β ^ 2 / (-2 * M) < t := by
    dsimp [t]
    nlinarith [le_max_right 0 (β ^ 2 / (-2 * M))]
  have ht_pos : 0 < t := by
    dsimp [t]
    nlinarith [le_max_left 0 (β ^ 2 / (-2 * M))]
  have hsqrt_lt : Real.sqrt (t ^ 2 + β ^ 2) < t - M := by
    -- The choice of `t` forces the square-root term strictly below `t - M`.
    have htm_nonneg : 0 ≤ t - M := by
      nlinarith
    rw [Real.sqrt_lt (by positivity) htm_nonneg]
    have hβbound : β ^ 2 < (-2 * M) * t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((div_lt_iff₀ hMneg).1 htbound)
    nlinarith [hβbound]
  refine ⟨t • y, ?_⟩
  -- Along the boundary ray, the value simplifies to `t - √(t^2 + β^2)`.
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, smooth_norm_penalty_apply,
    norm_smul, Real.norm_of_nonneg ht_pos.le, hy, one_pow, mul_one]
  linarith

/-- For a positive parameter and `1 < ‖y‖`, the conjugate integrand along the ray through the
normalized vector `y / ‖y‖` exceeds every real threshold. -/
theorem exists_lt_inner_sub_smooth_norm_penalty_of_one_lt_norm
    (β : ℝ) (hβ : 0 < β) (y : E) (hy : 1 < ‖y‖) :
    ∀ M : ℝ, ∃ x : E,
      M < inner ℝ x y - smooth_norm_penalty β x := by
  intro M
  have hy_gap : 0 < ‖y‖ - 1 := sub_pos.mpr hy
  have hynz : y ≠ 0 := by
    intro hy0
    have : ¬ (1 < ‖(0 : E)‖) := by simp
    exact this (by simpa [hy0] using hy)
  let t : ℝ := max 0 ((M + β) / (‖y‖ - 1)) + 1
  let u : E := ‖y‖⁻¹ • y
  have htbound : (M + β) / (‖y‖ - 1) < t := by
    dsimp [t]
    nlinarith [le_max_right 0 ((M + β) / (‖y‖ - 1))]
  have ht_pos : 0 < t := by
    dsimp [t]
    nlinarith [le_max_left 0 ((M + β) / (‖y‖ - 1))]
  have hu_norm : ‖u‖ = 1 := by
    -- Normalizing by `‖y‖` produces a unit vector because `y ≠ 0`.
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hynz)]
  have huy : inner ℝ u y = ‖y‖ := by
    -- The normalized direction extracts the full norm in the inner product.
    calc
      inner ℝ u y = inner ℝ (‖y‖⁻¹ • y) y := by rfl
      _ = ‖y‖⁻¹ * inner ℝ y y := by rw [real_inner_smul_left]
      _ = ‖y‖⁻¹ * ‖y‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = ‖y‖ := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hynz), one_mul]
  have hsmooth_le : smooth_norm_penalty β (t • u) ≤ t + β := by
    -- On the unit ray, `√(t^2 + β^2)` is bounded above by `t + β`.
    rw [smooth_norm_penalty_apply, norm_smul, hu_norm, Real.norm_of_nonneg ht_pos.le, mul_one]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg ht_pos.le hβ.le)).1
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg ht_pos.le hβ.le]
  refine ⟨t • u, ?_⟩
  -- The linear term grows like `t * ‖y‖`, while the penalty grows at most like `t + β`.
  calc
    M < t * ‖y‖ - (t + β) := by
          have hmul : M + β < t * (‖y‖ - 1) := by
            rwa [div_lt_iff₀ hy_gap] at htbound
          nlinarith
    _ ≤ inner ℝ (t • u) y - smooth_norm_penalty β (t • u) := by
          rw [real_inner_smul_left, huy]
          nlinarith [hsmooth_le]

/-- For a positive parameter and `‖y‖ ≤ 1`, the whole-space conjugate of the smooth norm penalty
at `y` is the real value `(-β) * √(1 - ‖y‖ ^ 2)` coerced to `EReal`. -/
theorem smooth_norm_penalty_conjugate_eq_of_norm_le_one
    (β : ℝ) (hβ : 0 < β) (y : E) (hy : ‖y‖ ≤ 1) :
    conjugateFunctional Set.univ (smooth_norm_penalty β) y =
      (((-β) * Real.sqrt (1 - ‖y‖ ^ 2) : ℝ) : EReal) := by
  rw [conjugateFunctional_univ_eq_sSup_range]
  refine le_antisymm ?_ ?_
  · -- Every point of the range is controlled by the closed-ball upper bound.
    refine sSup_le fun z hz ↦ ?_
    rcases hz with ⟨x, rfl⟩
    exact EReal.coe_le_coe (by
      have hbound := dual_term_le_smooth_norm_penalty β hβ x y hy
      nlinarith)
  · by_cases hylt : ‖y‖ < 1
    · -- Inside the open ball, the explicit optimizer attains the value.
      refine le_sSup ?_
      refine ⟨(β / Real.sqrt (1 - ‖y‖ ^ 2)) • y, ?_⟩
      exact congrArg (fun r : ℝ => (r : EReal))
          (smooth_norm_penalty_conjugate_interior_witness β hβ y hylt)
    · -- On the boundary, values along the ray `t • y` approach `0` from below.
      have hyeq : ‖y‖ = 1 := by
        nlinarith
      have htarget :
          (((-β) * Real.sqrt (1 - ‖y‖ ^ 2) : ℝ) : EReal) = 0 := by
        rw [hyeq]
        simp
      rw [htarget]
      refine le_of_forall_lt fun c hc ↦ ?_
      rcases EReal.exists_rat_btwn_of_lt hc with ⟨q, hcq, hq0⟩
      have hqreal : (q : ℝ) < 0 := EReal.coe_lt_coe_iff.1 (by simpa only [EReal.coe_zero] using hq0)
      rcases exists_lt_inner_sub_smooth_norm_penalty_of_norm_eq_one β hβ y hyeq (q : ℝ) hqreal with
        ⟨x, hx⟩
      exact lt_of_lt_of_le (lt_trans hcq (EReal.coe_lt_coe hx)) (le_sSup ⟨x, rfl⟩)

/-- For a positive parameter and `1 < ‖y‖`, the whole-space conjugate of the smooth norm penalty
at `y` is positive infinity. -/
theorem smooth_norm_penalty_conjugate_eq_top_of_one_lt_norm
    (β : ℝ) (hβ : 0 < β) (y : E) (hy : 1 < ‖y‖) :
    conjugateFunctional Set.univ (smooth_norm_penalty β) y = ⊤ := by
  rw [conjugateFunctional_univ_eq_sSup_range, EReal.eq_top_iff_forall_lt]
  intro M
  rcases exists_lt_inner_sub_smooth_norm_penalty_of_one_lt_norm β hβ y hy M with ⟨x, hx⟩
  -- A real witness above `M` yields an `EReal` witness below the supremum.
  refine lt_of_lt_of_le ?_ (le_sSup ⟨x, rfl⟩)
  exact EReal.coe_lt_coe hx

/-- For `0 < β`, the whole-space conjugate of the smooth norm penalty at `y` is
`(-β) * √(1 - ‖y‖ ^ 2)` coerced to `EReal` on the closed unit ball and positive infinity
outside it. -/
theorem smooth_norm_penalty_conjugate_eq
    (β : ℝ) (hβ : 0 < β) (y : E) :
    conjugateFunctional Set.univ (smooth_norm_penalty β) y =
      if ‖y‖ ≤ 1 then (((-β) * Real.sqrt (1 - ‖y‖ ^ 2) : ℝ) : EReal) else ⊤ := by
  by_cases hy : ‖y‖ ≤ 1
  · rw [ite_eq_left hy]
    exact smooth_norm_penalty_conjugate_eq_of_norm_le_one β hβ y hy
  · rw [ite_eq_right hy]
    exact smooth_norm_penalty_conjugate_eq_top_of_one_lt_norm β hβ y (lt_of_not_ge hy)

/-- For a positive parameter, the conjugate set of the smooth norm penalty on the whole space
is the closed unit ball. -/
theorem mem_smooth_norm_penalty_conjugate_set_iff
    (β : ℝ) (hβ : 0 < β) (y : E) :
    y ∈ conjugateSet Set.univ (smooth_norm_penalty β) ↔ ‖y‖ ≤ 1 := by
  rw [mem_conjugateSet_iff]
  constructor
  · -- A finite conjugate value cannot coincide with the `⊤` case.
    intro hyfin
    by_contra hy'
    have hygt : 1 < ‖y‖ := lt_of_not_ge hy'
    rw [smooth_norm_penalty_conjugate_eq_top_of_one_lt_norm β hβ y hygt] at hyfin
    simp at hyfin
  · -- Inside the closed unit ball, the explicit finite-value formula is below `⊤`.
    intro hy'
    rw [smooth_norm_penalty_conjugate_eq_of_norm_le_one β hβ y hy']
    exact EReal.coe_lt_top _

/-- For a positive parameter, the smooth norm penalty at `x` is the supremum of
`y ↦ inner ℝ x y + β * √(1 - ‖y‖ ^ 2)` over the closed unit ball. -/
theorem smooth_norm_penalty_eq_sSup_closed_unit_ball
    (β : ℝ) (hβ : 0 < β) (x : E) :
    smooth_norm_penalty β x =
      sSup ((fun y : E ↦
        inner ℝ x y + β * Real.sqrt (1 - ‖y‖ ^ 2)) ''
        Metric.closedBall (0 : E) 1) := by
  let s : Set ℝ :=
    (fun y : E ↦ inner ℝ x y + β * Real.sqrt (1 - ‖y‖ ^ 2)) ''
      Metric.closedBall (0 : E) 1
  have hs_mem : smooth_norm_penalty β x ∈ s := by
    rcases smooth_norm_penalty_dual_witness_attains β hβ x with ⟨hy0, hvalue⟩
    exact ⟨(smooth_norm_penalty β x)⁻¹ • x, hy0, hvalue⟩
  have hs_bdd : BddAbove s := by
    refine ⟨smooth_norm_penalty β x, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    exact dual_term_le_smooth_norm_penalty β hβ x y (mem_closedBall_zero_iff.1 hy)
  refine le_antisymm ?_ ?_
  · -- The explicit witness attains the supremum value.
    change smooth_norm_penalty β x ≤ sSup s
    exact le_csSup hs_bdd hs_mem
  · -- Every point of the image set is bounded above by `smooth_norm_penalty β x`.
    change sSup s ≤ smooth_norm_penalty β x
    refine csSup_le ⟨_, hs_mem⟩ ?_
    rintro z ⟨y, hy, rfl⟩
    exact dual_term_le_smooth_norm_penalty β hβ x y (mem_closedBall_zero_iff.1 hy)

/-- For `0 < β`, the supremum of `y ↦ inner ℝ x y + β * √(1 - ‖y‖ ^ 2)` over the
closed unit ball is `√(‖x‖ ^ 2 + β ^ 2)`. -/
theorem sSup_smooth_norm_dual_eq_sqrt
    (β : ℝ) (hβ : 0 < β) (x : E) :
    sSup ((fun y : E ↦
      inner ℝ x y + β * Real.sqrt (1 - ‖y‖ ^ 2)) '' Metric.closedBall (0 : E) 1) =
      Real.sqrt (‖x‖ ^ 2 + β ^ 2) := by
  simpa only [smooth_norm_penalty_apply] using
    (smooth_norm_penalty_eq_sSup_closed_unit_ball β hβ x).symm

end ConvexAnalysis
