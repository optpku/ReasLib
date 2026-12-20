/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.LeastSquares.GaussNewton.QuadraticResidual
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss–Newton dynamics for a quadratic residual

For residuals `x` and `λ x² + x - 1`, the scalar Gauss–Newton update fixes zero
and has derivative `λ` there, with a quadratic remainder. When `|λ| < 1 / 4`
and `|x₀| < 1`, the orbit converges to zero with a geometric bound of
`(7 / 8)^k |x₀|`. When `|λ| > 1`, some nonzero starting value gives an orbit
that fails to converge to zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 7.2.
-/

@[expose] public section

open Asymptotics
open scoped Topology

noncomputable section

namespace GaussNewton.QuadraticResidual

/-- The factor multiplying `x` in the Gauss–Newton step is `(2 λ² x² + λ x + 2 λ) / (1 + (2 λ x +
1)^2)`. -/
abbrev multiplier (lam x : ℝ) : ℝ :=
  (2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam) /
    (1 + (2 * lam * x + 1) ^ (2 : ℕ))

/-- The Gauss-Newton step factors as `x` times an explicit multiplier. -/
theorem step_eq_mul_multiplier (lam x : ℝ) :
    step lam x = x * multiplier lam x := by
  -- Factor a single copy of `x` out of the cubic numerator.
  rw [step_eq, multiplier]
  field_simp [denominator_ne lam x]

/-- Any scalar root of `2 λ² x² + 3 λ x + 2 - 2 λ = 0` is a fixed point of the scalar Gauss-Newton
step. -/
theorem step_eq_self_of_fixedPointPolynomial
    (lam x : ℝ)
    (hpoly : 2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + 3 * lam * x + 2 - 2 * lam = 0) :
    step lam x = x := by
  rw [step_eq_mul_multiplier]
  have hmult : multiplier lam x = 1 := by
    -- The fixed-point polynomial is exactly the cleared-denominator identity `m(λ, x) = 1`.
    rw [multiplier]
    apply (div_eq_iff (denominator_ne lam x)).2
    nlinarith [hpoly]
  simp [hmult]

/-- The quadratic remainder factor in `step λ x - λ x = x² * remainder λ x` is `(λ + 2 λ² x - 4 λ²
- 4 λ³ x) / (1 + (2 λ x + 1)^2)`. -/
abbrev remainder (lam x : ℝ) : ℝ :=
  (lam + 2 * lam ^ (2 : ℕ) * x - 4 * lam ^ (2 : ℕ) - 4 * lam ^ (3 : ℕ) * x) /
    (1 + (2 * lam * x + 1) ^ (2 : ℕ))

/-- Subtracting the linear part `λ x` leaves a quadratic remainder. -/
theorem step_sub_mul_eq_sq_remainder (lam x : ℝ) :
    step lam x - lam * x =
      x ^ (2 : ℕ) * remainder lam x := by
  -- Clear the common denominator and expand the numerator once.
  rw [step_eq, remainder]
  field_simp [denominator_ne lam x]
  ring_nf

/-- The multiplier tends to `λ` as `x → 0`. -/
theorem multiplier_tendsto (lam : ℝ) :
    Filter.Tendsto (multiplier lam) (𝓝 (0 : ℝ)) (𝓝 lam) := by
  -- The multiplier is a rational function with denominator `2` at `x = 0`, so continuity
  -- gives the limit once we record that denominator value is nonzero.
  have hcont :
      ContinuousAt
        (fun x : ℝ ↦
          (2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam) /
            (1 + (2 * lam * x + 1) ^ (2 : ℕ))) 0 := by
    have hnum :
        ContinuousAt (fun x : ℝ ↦ 2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam) 0 := by
      fun_prop
    have hden :
        ContinuousAt (fun x : ℝ ↦ 1 + (2 * lam * x + 1) ^ (2 : ℕ)) 0 := by
      fun_prop
    exact hnum.div hden (by norm_num)
  convert hcont.tendsto using 1
  ring_nf

/-- The two-step scalar multiplier tends to `λ²` as `x → 0`. -/
theorem twoStepMultiplier_tendsto (lam : ℝ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        multiplier lam (step lam x) *
          multiplier lam x)
      (𝓝 (0 : ℝ)) (𝓝 (lam ^ (2 : ℕ))) := by
  have hcont :
      ContinuousAt
        (fun x : ℝ ↦
          (2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) /
            (1 + (2 * lam * x + 1) ^ (2 : ℕ))) 0 := by
    have hnum :
        ContinuousAt
          (fun x : ℝ ↦
            2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) 0 := by
      fun_prop
    have hden :
        ContinuousAt (fun x : ℝ ↦ 1 + (2 * lam * x + 1) ^ (2 : ℕ)) 0 := by
      fun_prop
    exact hnum.div hden (by norm_num)
  have hstep_zero_formula :
      Filter.Tendsto
        (fun x : ℝ ↦
          (2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) /
            (1 + (2 * lam * x + 1) ^ (2 : ℕ)))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    -- The explicit rational formula has value `0` at the origin.
    convert hcont.tendsto using 1
    ring_nf
  have hstep_eq :
      step lam =
        fun x : ℝ ↦
          (2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) /
            (1 + (2 * lam * x + 1) ^ (2 : ℕ)) := by
    funext x
    exact step_eq lam x
  have hstep_zero :
      Filter.Tendsto (step lam) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [hstep_eq] using hstep_zero_formula
  have houter :
      Filter.Tendsto
        (fun x : ℝ ↦ multiplier lam (step lam x))
        (𝓝 (0 : ℝ)) (𝓝 lam) :=
    (multiplier_tendsto lam).comp hstep_zero
  -- Multiply the two one-step multiplier limits to obtain the two-step limit.
  simpa [pow_two] using houter.mul (multiplier_tendsto lam)

/-- The quadratic remainder factor tends to `(λ - 4 λ²) / 2` as `x → 0`. -/
theorem remainder_tendsto (lam : ℝ) :
    Filter.Tendsto (remainder lam) (𝓝 (0 : ℝ))
      (𝓝 ((lam - 4 * lam ^ (2 : ℕ)) / 2)) := by
  -- The remainder factor is another rational function whose denominator is still `2` at `0`.
  have hcont :
      ContinuousAt
        (fun x : ℝ ↦
          (lam + 2 * lam ^ (2 : ℕ) * x - 4 * lam ^ (2 : ℕ) - 4 * lam ^ (3 : ℕ) * x) /
            (1 + (2 * lam * x + 1) ^ (2 : ℕ))) 0 := by
    have hnum :
        ContinuousAt
          (fun x : ℝ ↦ lam + 2 * lam ^ (2 : ℕ) * x - 4 * lam ^ (2 : ℕ) - 4 * lam ^ (3 : ℕ) * x) 0 := by
      fun_prop
    have hden :
        ContinuousAt (fun x : ℝ ↦ 1 + (2 * lam * x + 1) ^ (2 : ℕ)) 0 := by
      fun_prop
    exact hnum.div hden (by norm_num)
  convert hcont.tendsto using 1
  ring_nf

/-- Two scalar Gauss-Newton steps factor through the product of the two local multipliers. -/
theorem step_twice_eq_mul_multiplierProduct (lam x : ℝ) :
    step lam (step lam x) =
      x *
        (multiplier lam (step lam x) *
          multiplier lam x) := by
  -- Expand each step once through the scalar multiplier factorization and regroup the factors.
  rw [step_eq_mul_multiplier, step_eq_mul_multiplier]
  ring

/-- When `|λ| < 1 / 4` and `|x| < 1`, the absolute distance of the next iterate to zero is at most
`(7 / 8) * |x|`. -/
theorem abs_step_le_of_small_abs {lam x : ℝ}
    (hlam : |lam| < (1 / 4 : ℝ)) (hx : |x| < 1) :
    |step lam x| ≤ (7 / 8 : ℝ) * |x| := by
  have hlam_le : |lam| ≤ (1 / 4 : ℝ) := le_of_lt hlam
  have hx_le : |x| ≤ 1 := le_of_lt hx
  have hlam_sq : |lam| ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) := by
    nlinarith [abs_nonneg lam, hlam_le]
  have hx_sq : |x| ^ (2 : ℕ) ≤ (1 : ℝ) := by
    nlinarith [abs_nonneg x, hx_le]
  have hterm1 : 2 * |lam| ^ (2 : ℕ) * |x| ^ (2 : ℕ) ≤ (1 / 8 : ℝ) := by
    nlinarith [hlam_sq, hx_sq]
  have hterm2 : |lam| * |x| ≤ (1 / 4 : ℝ) := by
    nlinarith [abs_nonneg lam, abs_nonneg x, hlam_le, hx_le]
  have hterm3 : 2 * |lam| ≤ (1 / 2 : ℝ) := by
    nlinarith [hlam_le]
  have hnum_le :
      |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam|
        ≤ 2 * |lam| ^ (2 : ℕ) * |x| ^ (2 : ℕ) + |lam| * |x| + 2 * |lam| := by
    calc
      |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam|
          ≤ |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x| + |2 * lam| := by
              simpa [Real.norm_eq_abs, add_assoc] using
                norm_add_le (2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x) (2 * lam)
      _ ≤ |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ)| + |lam * x| + |2 * lam| := by
            have htri : |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x| ≤
                |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ)| + |lam * x| := by
              simpa [Real.norm_eq_abs] using
                norm_add_le (2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ)) (lam * x)
            nlinarith
      _ = 2 * |lam| ^ (2 : ℕ) * |x| ^ (2 : ℕ) + |lam| * |x| + 2 * |lam| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
  have hnum : |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam| ≤ (7 / 8 : ℝ) := by
    nlinarith [hnum_le, hterm1, hterm2, hterm3]
  have hden_pos : 0 < |1 + (2 * lam * x + 1) ^ (2 : ℕ)| := by
    rw [abs_of_pos (denominator_pos lam x)]
    exact denominator_pos lam x
  have hden_ge : (1 : ℝ) ≤ |1 + (2 * lam * x + 1) ^ (2 : ℕ)| := by
    rw [abs_of_pos (denominator_pos lam x)]
    nlinarith
  have hmult : |multiplier lam x| ≤ (7 / 8 : ℝ) := by
    rw [multiplier, abs_div]
    have hfrac :
        |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam| /
            |1 + (2 * lam * x + 1) ^ (2 : ℕ)|
          ≤ |2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam| := by
      refine (div_le_iff₀ hden_pos).2 ?_
      have hmul := mul_le_mul_of_nonneg_left hden_ge
        (abs_nonneg (2 * lam ^ (2 : ℕ) * x ^ (2 : ℕ) + lam * x + 2 * lam))
      simpa [one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
    exact le_trans hfrac hnum
  -- Convert the uniform multiplier bound into the one-step decay estimate.
  calc
    |step lam x|
        = |x| * |multiplier lam x| := by
            rw [step_eq_mul_multiplier, abs_mul]
    _ ≤ |x| * (7 / 8 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hmult (abs_nonneg x)
    _ = (7 / 8 : ℝ) * |x| := by ring

/-- For `|λ| < 1 / 4` and `|x₀| < 1`, the scalar orbit is dominated by the geometric sequence
`(7/8)^n |x₀|`. -/
theorem abs_orbit_le_geometric {lam x0 : ℝ}
    (hlam : |lam| < (1 / 4 : ℝ)) (hx0 : |x0| < 1) :
    ∀ n : ℕ,
      |orbit lam x0 n| ≤ (7 / 8 : ℝ) ^ n * |x0| := by
  intro n
  induction n with
  | zero =>
      -- The zeroth orbit element is the initial value.
      simp [orbit, pointOrbit, point]
  | succ n ihn =>
      have hpow_le : (7 / 8 : ℝ) ^ n ≤ 1 := by
        exact pow_le_one₀ (by norm_num) (by norm_num : (7 / 8 : ℝ) ≤ 1)
      have horbit_le : |orbit lam x0 n| ≤ |x0| := by
        have hmajor : (7 / 8 : ℝ) ^ n * |x0| ≤ |x0| := by
          nlinarith [hpow_le, abs_nonneg x0]
        exact le_trans ihn hmajor
      have horbit_lt : |orbit lam x0 n| < 1 := by
        exact lt_of_le_of_lt horbit_le hx0
      calc
        |orbit lam x0 (n + 1)|
            = |step lam (orbit lam x0 n)| := by
                rw [orbit_succ]
        _ ≤ (7 / 8 : ℝ) * |orbit lam x0 n| := by
              exact abs_step_le_of_small_abs hlam horbit_lt
        _ ≤ (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ n * |x0|) := by
              exact mul_le_mul_of_nonneg_left ihn (by norm_num)
        _ = (7 / 8 : ℝ) ^ (n + 1) * |x0| := by
              rw [pow_succ]
              ring

/-- The Gauss-Newton step has the reference point `x* = 0` as a fixed point. -/
theorem isFixedPt_step_zero (lam : ℝ) :
    Function.IsFixedPt (step lam) 0 := by
  -- The explicit scalar formula vanishes at `x = 0`.
  rw [Function.IsFixedPt, step_eq]
  norm_num

/-- The Gauss-Newton update has the local expansion `x ↦ λ x + O(x^2)` at `x = 0`. -/
theorem step_sub_linear_isBigO (lam : ℝ) :
    (fun x : ℝ ↦ step lam x - lam * x) =O[𝓝 (0 : ℝ)] fun x : ℝ ↦
      x ^ (2 : ℕ) := by
  let limit : ℝ := (lam - 4 * lam ^ (2 : ℕ)) / 2
  have hRemBound :
      ∀ᶠ x in 𝓝 (0 : ℝ), |remainder lam x| ≤ |limit| + 1 := by
    have hNear :
        ∀ᶠ x in 𝓝 (0 : ℝ), remainder lam x ∈ Metric.ball limit 1 := by
      exact (remainder_tendsto lam).eventually (Metric.ball_mem_nhds limit zero_lt_one)
    filter_upwards [hNear] with x hx
    have hx' : |remainder lam x - limit| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hx
    have htriangle : |remainder lam x| ≤
        |remainder lam x - limit| + |limit| := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (_root_.abs_sub_le (remainder lam x) limit 0)
    nlinarith [htriangle, abs_nonneg (remainder lam x),
      abs_nonneg limit, le_of_lt hx']
  -- Rewrite the error exactly as `x^2` times the bounded remainder factor.
  refine IsBigO.of_bound (|limit| + 1) ?_
  filter_upwards [hRemBound] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, step_sub_mul_eq_sq_remainder, abs_mul]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hx (abs_nonneg (x ^ (2 : ℕ)))

/-- When `|λ|` is small enough, Gauss-Newton orbits that start sufficiently close to `x* = 0`
converge to `0`. -/
theorem orbit_tendsto_zero_of_small_abs :
    ∃ ε : Set.Ioi (0 : ℝ),
      ∀ {lam : ℝ}, |lam| < (ε : ℝ) →
        ∃ δ : Set.Ioi (0 : ℝ),
          ∀ {x0 : ℝ}, |x0| < (δ : ℝ) →
            Filter.Tendsto (orbit lam x0) Filter.atTop (𝓝 (0 : ℝ)) := by
  refine ⟨⟨(1 / 4 : ℝ), by norm_num⟩, ?_⟩
  intro lam hlam
  refine ⟨⟨(1 : ℝ), by norm_num⟩, ?_⟩
  intro x0 hx0
  have hbound := abs_orbit_le_geometric hlam hx0
  have hmajor :
      Filter.Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n * |x0|) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num : (7 / 8 : ℝ) < 1)).mul_const |x0|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- Squeeze the orbit norm between `0` and its geometric majorant.
  simpa [Real.norm_eq_abs] using
    (squeeze_zero' (Filter.Eventually.of_forall fun n ↦ abs_nonneg (orbit lam x0 n))
      (Filter.Eventually.of_forall hbound) hmajor)

/-- When `|λ|` is small enough, Gauss-Newton orbits that start sufficiently close to `x* = 0`
satisfy an eventual linear one-step error bound with some rate `c < 1`. -/
theorem orbit_eventually_linearRate_of_small_abs :
    ∃ ε : Set.Ioi (0 : ℝ),
      ∀ {lam : ℝ}, |lam| < (ε : ℝ) →
        ∃ δ : Set.Ioi (0 : ℝ), ∃ c : Set.Ico (0 : ℝ) 1,
          ∀ {x0 : ℝ}, |x0| < (δ : ℝ) →
            ∀ᶠ n in Filter.atTop,
              |orbit lam x0 (n + 1)| ≤
                (c : ℝ) * |orbit lam x0 n| := by
  refine ⟨⟨(1 / 4 : ℝ), by norm_num⟩, ?_⟩
  intro lam hlam
  refine ⟨⟨(1 : ℝ), by norm_num⟩, ⟨⟨(7 / 8 : ℝ), by norm_num, by norm_num⟩, ?_⟩⟩
  intro x0 hx0
  have hbound := abs_orbit_le_geometric hlam hx0
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hpow_le : (7 / 8 : ℝ) ^ n ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num : (7 / 8 : ℝ) ≤ 1)
  have horbit_le : |orbit lam x0 n| ≤ |x0| := by
    have hmajor : (7 / 8 : ℝ) ^ n * |x0| ≤ |x0| := by
      nlinarith [hpow_le, abs_nonneg x0]
    exact le_trans (hbound n) hmajor
  have horbit_lt : |orbit lam x0 n| < 1 := by
    exact lt_of_le_of_lt horbit_le hx0
  -- The orbit remains inside the small box, so the same `7/8` decay bound applies at every step.
  rw [orbit_succ]
  exact abs_step_le_of_small_abs
    (lam := lam) (x := orbit lam x0 n) hlam horbit_lt

/-- If `|λ| > 1`, some nonzero starting value has a scalar Gauss–Newton orbit that fails to
converge to the reference fixed point zero. -/
theorem orbit_notTendsto_zero_of_one_lt_abs
    {lam : ℝ} (hlam : 1 < |lam|) :
    ∃ x0 : ℝ, x0 ≠ 0 ∧
        ¬ Filter.Tendsto (orbit lam x0) Filter.atTop (𝓝 (0 : ℝ)) := by
  have hsplit : 1 < lam ∨ lam < -1 := by
    by_cases hnonneg : 0 ≤ lam
    · left
      rwa [abs_of_nonneg hnonneg] at hlam
    · right
      have hlt : lam < 0 := lt_of_not_ge hnonneg
      have habs : 1 < -lam := by
        rwa [abs_of_neg hlt] at hlam
      nlinarith
  rcases hsplit with hpos | hneg
  · let x0 : ℝ := (-3 + Real.sqrt (16 * lam - 7)) / (4 * lam)
    have hdisc_nonneg : 0 ≤ 16 * lam - 7 := by
      nlinarith
    have hsqrt_gt : 3 < Real.sqrt (16 * lam - 7) := by
      have hdisc_gt : 9 < 16 * lam - 7 := by
        nlinarith
      nlinarith [Real.sq_sqrt hdisc_nonneg, Real.sqrt_nonneg (16 * lam - 7)]
    have hx0_pos : 0 < x0 := by
      -- The positive-`λ` fixed-point witness comes from the positive quadratic root.
      have hden_pos : 0 < 4 * lam := by
        nlinarith
      have hnum_pos : 0 < -3 + Real.sqrt (16 * lam - 7) := by
        nlinarith
      dsimp [x0]
      exact div_pos hnum_pos hden_pos
    have hx0_ne : x0 ≠ 0 := ne_of_gt hx0_pos
    have hpoly :
        2 * lam ^ (2 : ℕ) * x0 ^ (2 : ℕ) + 3 * lam * x0 + 2 - 2 * lam = 0 := by
      -- Clearing the denominator shows that the quadratic root satisfies the fixed-point
      -- polynomial exactly.
      have hden_ne : (4 * lam : ℝ) ≠ 0 := by
        nlinarith
      calc
        2 * lam ^ (2 : ℕ) * x0 ^ (2 : ℕ) + 3 * lam * x0 + 2 - 2 * lam
            = ((Real.sqrt (16 * lam - 7)) ^ (2 : ℕ) - (16 * lam - 7)) / 8 := by
                dsimp [x0]
                field_simp [hden_ne]
                ring
        _ = 0 := by
              rw [Real.sq_sqrt hdisc_nonneg]
              ring
    have hfix : step lam x0 = x0 :=
      step_eq_self_of_fixedPointPolynomial lam x0 hpoly
    have horbit_const : ∀ n : ℕ, orbit lam x0 n = x0 := by
      intro n
      rw [orbit_eq_iterate_step]
      induction n with
      | zero =>
          rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih, hfix]
    refine ⟨x0, hx0_ne, ?_⟩
    intro hTendsto
    have hconst : orbit lam x0 = fun _ : ℕ ↦ x0 := by
      funext n
      exact horbit_const n
    have hconst_zero : Filter.Tendsto (fun _ : ℕ ↦ x0) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa [hconst] using hTendsto
    have hx0_eq : (0 : ℝ) = x0 := tendsto_nhds_unique hconst_zero tendsto_const_nhds
    exact hx0_ne hx0_eq.symm
  · let g : ℝ → ℝ := step lam
    let h : ℝ → ℝ := fun x ↦ g (g x) - x
    let product : ℝ → ℝ := fun x ↦
      multiplier lam (g x) * multiplier lam x
    let b : ℝ := -1 / lam
    have hlam_ne : lam ≠ 0 := by
      nlinarith
    have hb_pos : 0 < b := by
      dsimp [b]
      exact div_pos_of_neg_of_neg (by norm_num) (by nlinarith)
    have hlam_sq_gt : 1 < lam ^ (2 : ℕ) := by
      nlinarith
    have hprod_mem : {x : ℝ | 1 < product x} ∈ 𝓝 (0 : ℝ) := by
      exact (twoStepMultiplier_tendsto lam).eventually (Ioi_mem_nhds hlam_sq_gt)
    rcases Metric.mem_nhds_iff.mp hprod_mem with ⟨δ, hδ_pos, hδsub⟩
    let a : ℝ := min (δ / 2) (b / 2)
    have ha_pos : 0 < a := by
      dsimp [a]
      have hb_half_pos : 0 < b / 2 := by positivity
      positivity
    have ha_lt_b : a < b := by
      dsimp [a]
      have hb_half_lt : b / 2 < b := by nlinarith
      exact lt_of_le_of_lt (min_le_right _ _) hb_half_lt
    have ha_mem_ball : a ∈ Metric.ball (0 : ℝ) δ := by
      -- Pick `a` inside the small neighborhood where the two-step multiplier is `> 1`.
      simp [Metric.mem_ball, abs_of_pos ha_pos]
      dsimp [a]
      have hhalf_lt : δ / 2 < δ := by nlinarith
      exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
    have hprod_a_gt : 1 < product a := hδsub ha_mem_ball
    have hga_gt : 0 < h a := by
      -- At the small positive point `a`, the two-step multiplier exceeds `1`.
      dsimp [h, g, product]
      rw [step_twice_eq_mul_multiplierProduct]
      nlinarith [ha_pos, hprod_a_gt]
    have hg_b :
        g b = -(2 * lam + 1) / (2 * lam) := by
      -- The special endpoint `b = -1 / λ` simplifies the first Gauss-Newton step.
      dsimp [g, b]
      rw [step_eq]
      field_simp [hlam_ne]
      ring_nf
    have hh_b :
        h b = -((2 * lam - 1) * (2 * lam ^ (2 : ℕ) + lam + 2)) /
          (2 * lam * (4 * lam ^ (2 : ℕ) + 1)) := by
      -- Evaluating the two-step deviation at `b = -1 / λ` gives an explicit negative quantity.
      dsimp [h, b]
      have hg_b' : g (-1 / lam) = -(2 * lam + 1) / (2 * lam) := by
        simpa [b] using hg_b
      rw [hg_b']
      dsimp [g]
      rw [step_eq]
      field_simp [hlam_ne]
      ring_nf
    have hh_b_lt : h b < 0 := by
      have hquad_pos : 0 < 2 * lam ^ (2 : ℕ) + lam + 2 := by
        nlinarith
      have hnum_neg : (2 * lam - 1) * (2 * lam ^ (2 : ℕ) + lam + 2) < 0 := by
        nlinarith
      have hden_neg : 2 * lam * (4 * lam ^ (2 : ℕ) + 1) < 0 := by
        nlinarith
      rw [hh_b]
      have hneg_num_pos : 0 < -((2 * lam - 1) * (2 * lam ^ (2 : ℕ) + lam + 2)) := by
        nlinarith
      exact div_neg_of_pos_of_neg hneg_num_pos hden_neg
    have hcontStep : Continuous g := by
      have hcont :
          Continuous
            (fun x : ℝ ↦
              (2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) /
                (1 + (2 * lam * x + 1) ^ (2 : ℕ))) := by
        have hnum :
            Continuous
              (fun x : ℝ ↦
                2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) := by
          fun_prop
        have hden : Continuous (fun x : ℝ ↦ 1 + (2 * lam * x + 1) ^ (2 : ℕ)) := by
          fun_prop
        exact hnum.div hden (fun x ↦ denominator_ne lam x)
      have hg_eq :
          g =
            fun x : ℝ ↦
              (2 * lam ^ (2 : ℕ) * x ^ (3 : ℕ) + lam * x ^ (2 : ℕ) + 2 * lam * x) /
                (1 + (2 * lam * x + 1) ^ (2 : ℕ)) := by
        funext x
        simpa [g] using step_eq lam x
      simpa [hg_eq] using hcont
    have hcontH : Continuous h := by
      -- The two-step deviation is continuous because the one-step map is continuous.
      exact hcontStep.comp hcontStep |>.sub continuous_id
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (h b) (h a) := by
      exact ⟨hh_b_lt.le, hga_gt.le⟩
    have hroot_image : (0 : ℝ) ∈ h '' Set.Icc a b := by
      exact intermediate_value_Icc' ha_lt_b.le hcontH.continuousOn hzero_mem
    rcases hroot_image with ⟨x0, hx0Icc, hx0root⟩
    have hx0_pos : 0 < x0 := lt_of_lt_of_le ha_pos hx0Icc.1
    have hx0_ne : x0 ≠ 0 := ne_of_gt hx0_pos
    have htwoFix : g (g x0) = x0 := by
      dsimp [h] at hx0root
      linarith
    have heven_const : ∀ n : ℕ, orbit lam x0 (2 * n) = x0 := by
      intro n
      induction n with
      | zero =>
          simp [orbit, pointOrbit, point]
      | succ n ih =>
          have hindex : 2 * (n + 1) = (2 * n + 1) + 1 := by
            omega
          rw [hindex, orbit_succ, orbit_succ, ih]
          simpa [g] using htwoFix
    refine ⟨x0, hx0_ne, ?_⟩
    intro hTendsto
    have hEven :
        Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
      have hStrict : StrictMono (fun n : ℕ ↦ 2 * n) := by
        intro m n hmn
        exact Nat.mul_lt_mul_of_pos_left hmn (by decide : 0 < 2)
      exact hStrict.tendsto_atTop
    have hEvenTendsto :
        Filter.Tendsto (fun n : ℕ ↦ orbit lam x0 (2 * n))
          Filter.atTop (𝓝 (0 : ℝ)) :=
      hTendsto.comp hEven
    have hconstEven : (fun n : ℕ ↦ orbit lam x0 (2 * n)) = fun _ : ℕ ↦ x0 := by
      funext n
      exact heven_const n
    have hconst_zero : Filter.Tendsto (fun _ : ℕ ↦ x0) Filter.atTop (𝓝 (0 : ℝ)) := by
      convert hEvenTendsto using 1
      exact hconstEven.symm
    have hx0_eq : (0 : ℝ) = x0 := tendsto_nhds_unique hconst_zero tendsto_const_nhds
    exact hx0_ne hx0_eq.symm

/-- The derivative of the Gauss-Newton update at `x = 0` is `λ`. -/
theorem hasDerivAt_step_zero (lam : ℝ) :
    HasDerivAt (step lam) lam 0 := by
  have hzero : step lam 0 = 0 :=
    isFixedPt_step_zero lam
  have hError :
      (fun x : ℝ ↦ step lam x - step lam 0 - (x - 0) * lam)
        =O[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ (2 : ℕ) := by
    -- Recenter the big-O statement at the fixed point `x* = 0`.
    simpa [hzero, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_comm] using
      step_sub_linear_isBigO lam
  have hLittle :
      (fun x : ℝ ↦ step lam x - step lam 0 - (x - 0) * lam)
        =o[𝓝 (0 : ℝ)] fun x : ℝ ↦ x - 0 := by
    -- Compose the quadratic error estimate with the standard `x^2 = o(x)` fact.
    simpa using hError.trans_isLittleO (isLittleO_pow_id (by norm_num : (1 : ℕ) < 2))
  exact HasDerivAt.of_isLittleO hLittle

end GaussNewton.QuadraticResidual

end
