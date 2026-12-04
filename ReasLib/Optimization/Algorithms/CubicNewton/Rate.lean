/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Optimization.BestValue.GradientNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence rates for cubic Newton methods

A gradient bound for the objective gap and a one-step descent bound imply geometric
contraction of the cubic Newton objective gaps. An initial cubic gap estimate gives
an exponential bound and a logarithmic iteration budget for a prescribed accuracy.
For accelerated runs, gap and descent estimates on finite windows give inverse-square
and inverse power `8 / 3` bounds on the smallest gradient norm among the sampled iterates.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004),
  Section 4.2.
-/

public section

open scoped Gradient

namespace CubicNewton

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {x : ℕ → E} {xStar : E} {σ₃ L₃ : NNRealˣ}

/-- The global gradient-gap estimate and the one-step descent estimate imply that
`√σ₃` times the next objective gap is at most `2 √L₃` times the objective drop.
Equivalently, the drop controls the next gap with factor `(1 / 2) √(σ₃ / L₃)`. -/
theorem scaled_next_gap_le_drop
    (hgap :
      ∀ z : E,
        (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f z - f xStar) ≤
          (2 : ℝ) * Real.rpow ‖∇ f z‖ (3 / 2 : ℝ))
    (hdescent :
      ∀ k : ℕ,
        Real.rpow ‖∇ f (x (k + 1))‖ (3 / 2 : ℝ) ≤
          (3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))
    (k : ℕ) :
    Real.sqrt (σ₃ : ℝ) * (f (x (k + 1)) - f xStar) ≤
      (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))) := by
  -- Compare the next-gap lower bound with the one-step descent estimate at the same iterate.
  have hcombined :
      (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f (x (k + 1)) - f xStar) ≤
        (2 : ℝ) * ((3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1)))) := by
    exact (hgap (x (k + 1))).trans (mul_le_mul_of_nonneg_left (hdescent k) (by norm_num))
  -- Divide the combined inequality by `3` to recover the advertised coefficient.
  calc
    Real.sqrt (σ₃ : ℝ) * (f (x (k + 1)) - f xStar)
        = ((1 : ℝ) / 3 : ℝ) * ((3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f (x (k + 1)) - f xStar)) := by ring
    _ ≤ ((1 : ℝ) / 3 : ℝ) *
          ((2 : ℝ) * ((3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))) := by
      exact mul_le_mul_of_nonneg_left hcombined (by norm_num)
    _ = (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))) := by ring

/-- Under the global gradient-gap and one-step descent estimates, the next objective
gap is bounded by the current gap times `2 √L₃ / (2 √L₃ + √σ₃)`. -/
lemma gap_step_le
    (hgap :
      ∀ z : E,
        (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f z - f xStar) ≤
          (2 : ℝ) * Real.rpow ‖∇ f z‖ (3 / 2 : ℝ))
    (hdescent :
      ∀ k : ℕ,
        Real.rpow ‖∇ f (x (k + 1))‖ (3 / 2 : ℝ) ≤
          (3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))
    (k : ℕ) :
    (f (x (k + 1)) - f xStar) ≤
      ((2 * Real.sqrt (L₃ : ℝ)) / (2 * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
        (f (x k) - f xStar) := by
  have hdrop := scaled_next_gap_le_drop hgap hdescent k
  have hscaled :
      (((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) * (f (x (k + 1)) - f xStar)) ≤
        (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f xStar) := by
    -- Move the next-gap term to the left to expose the contraction denominator.
    have hsum :
        (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x (k + 1)) - f xStar) +
            Real.sqrt (σ₃ : ℝ) * (f (x (k + 1)) - f xStar) ≤
          (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x (k + 1)) - f xStar) +
            (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hdrop ((2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x (k + 1)) - f xStar))
    calc
      (((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) * (f (x (k + 1)) - f xStar))
          = (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x (k + 1)) - f xStar) +
              Real.sqrt (σ₃ : ℝ) * (f (x (k + 1)) - f xStar) := by ring
      _ ≤ (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x (k + 1)) - f xStar) +
            (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))) := hsum
      _ = (2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f xStar) := by
        ring
  have hL₃_nonzero : (L₃ : ℝ) ≠ 0 := by
    exact NNReal.coe_ne_zero.2 (Units.ne_zero L₃)
  have hL₃_pos : 0 < (L₃ : ℝ) := by
    exact lt_of_le_of_ne (by positivity) hL₃_nonzero.symm
  have hsqrtL_pos : 0 < Real.sqrt (L₃ : ℝ) := Real.sqrt_pos.2 hL₃_pos
  have hdenom_pos :
      0 < (2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ) := by
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hsqrtL_pos) (by positivity)
  have hdiv :
      (f (x (k + 1)) - f xStar) ≤
        ((2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f xStar)) /
          ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) := by
    exact (le_div_iff₀ hdenom_pos).2 (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
  -- Rewrite the normalized quotient exactly as the contraction factor `ρ`.
  calc
    (f (x (k + 1)) - f xStar) ≤
        ((2 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f xStar)) /
          ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) := hdiv
    _ = (((2 : ℝ) * Real.sqrt (L₃ : ℝ)) /
          ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) * (f (x k) - f xStar) := by
      ring

/-- The global gradient-gap and one-step descent estimates give a geometric bound
on the objective gap from iterate one. For `k ≥ 1` the factor is `ρ^(k-1)`, where
`ρ = 2 √L₃ / (2 √L₃ + √σ₃) = (1 + (1 / 2) √(σ₃ / L₃))⁻¹`. -/
theorem gap_le_geometric
    (hgap :
      ∀ z : E,
        (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f z - f xStar) ≤
          (2 : ℝ) * Real.rpow ‖∇ f z‖ (3 / 2 : ℝ))
    (hdescent :
      ∀ k : ℕ,
        Real.rpow ‖∇ f (x (k + 1))‖ (3 / 2 : ℝ) ≤
          (3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k) - f xStar) ≤
      ((2 * Real.sqrt (L₃ : ℝ)) / (2 * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) ^ (k - 1) *
        (f (x 1) - f xStar) := by
  let ρ : ℝ := ((2 * Real.sqrt (L₃ : ℝ)) / (2 * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)))
  have hρ_nonneg : 0 ≤ ρ := by
    show 0 ≤
      ((2 : ℝ) * Real.sqrt (L₃ : ℝ)) /
        ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))
    positivity
  -- Iterate the scalar recurrence from the first iterate onward.
  have hiter : ∀ n : ℕ, (f (x (n + 1)) - f xStar) ≤ ρ ^ n * (f (x 1) - f xStar) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        calc
          (f (x ((n + 1) + 1)) - f xStar) ≤ ρ * (f (x (n + 1)) - f xStar) :=
            gap_step_le hgap hdescent (n + 1)
          _ ≤ ρ * (ρ ^ n * (f (x 1) - f xStar)) := by
            exact mul_le_mul_of_nonneg_left ih hρ_nonneg
          _ = ρ ^ (n + 1) * (f (x 1) - f xStar) := by
            rw [pow_succ]
            ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_comm] using hiter n

/-- For positive parameters `σ₃` and `L₃`, the `n`th power of the contraction
factor `2 √L₃ / (2 √L₃ + √σ₃)` is at most `exp (-√σ₃ n / (2 √L₃ + √σ₃))`. -/
lemma contraction_pow_le_exp (n : ℕ) :
    ((2 * Real.sqrt (L₃ : ℝ)) / (2 * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) ^ n ≤
      Real.exp
        (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) /
          ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) := by
  let ρ : ℝ := ((2 * Real.sqrt (L₃ : ℝ)) / (2 * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)))
  let d : ℝ := (2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)
  let t : ℝ := Real.sqrt (σ₃ : ℝ) / d
  have hL₃_nonzero : (L₃ : ℝ) ≠ 0 := by
    exact NNReal.coe_ne_zero.2 (Units.ne_zero L₃)
  have hL₃_pos : 0 < (L₃ : ℝ) := by
    exact lt_of_le_of_ne (by positivity) hL₃_nonzero.symm
  have hsqrtL_pos : 0 < Real.sqrt (L₃ : ℝ) := Real.sqrt_pos.2 hL₃_pos
  have hd_pos : 0 < d := by
    dsimp [d]
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hsqrtL_pos) (by positivity)
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hρ_nonneg : 0 ≤ ρ := by
    show 0 ≤
      ((2 : ℝ) * Real.sqrt (L₃ : ℝ)) /
        ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))
    positivity
  have hrho_eq : ρ = 1 - t := by
    show
      ((2 : ℝ) * Real.sqrt (L₃ : ℝ)) /
        ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) = 1 - t
    dsimp [d, t]
    field_simp [hd_ne] <;> ring
  have hbase : ρ ≤ Real.exp (-t) := by
    rw [hrho_eq]
    exact Real.one_sub_le_exp_neg t
  -- Raise the one-step scalar bound to the `n`th power and rewrite the exponent.
  calc
    ρ ^ n ≤ (Real.exp (-t)) ^ n := by
      exact pow_le_pow_left₀ hρ_nonneg hbase n
    _ = Real.exp ((n : ℝ) * (-t)) := by
      rw [← Real.exp_nat_mul (-t) n]
    _ = Real.exp (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) / d) := by
      congr 1
      dsimp [t]
      ring
    _ = Real.exp
          (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) /
            ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) := by
      rfl

/-- The global gradient-gap and descent estimates, together with the initial bound
`3 (f(x₁) - f(xStar)) ≤ L₃ ‖x₀ - xStar‖³`, bound the gap at `k ≥ 1` by
`(L₃ / 3) ‖x₀ - xStar‖³` times `exp (-√σ₃ (k - 1) / (2 √L₃ + √σ₃))`. -/
theorem gap_le_exponential
    (hgap :
      ∀ z : E,
        (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f z - f xStar) ≤
          (2 : ℝ) * Real.rpow ‖∇ f z‖ (3 / 2 : ℝ))
    (hdescent :
      ∀ k : ℕ,
        Real.rpow ‖∇ f (x (k + 1))‖ (3 / 2 : ℝ) ≤
          (3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))
    (hinit :
      (3 : ℝ) * (f (x 1) - f xStar) ≤ (L₃ : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k) - f xStar) ≤
      Real.exp
          (-(Real.sqrt (σ₃ : ℝ) * (k - 1 : ℝ)) /
            ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
        (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by
  let ρ : ℝ := ((2 * Real.sqrt (L₃ : ℝ)) / (2 * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)))
  have hinit' :
      (f (x 1) - f xStar) ≤ (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by
    -- Normalize the initial estimate by dividing through by `3`.
    calc
      (f (x 1) - f xStar) = ((1 : ℝ) / 3 : ℝ) * ((3 : ℝ) * (f (x 1) - f xStar)) := by ring
      _ ≤ ((1 : ℝ) / 3 : ℝ) * ((L₃ : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hinit (by norm_num)
      _ = (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by ring
  have hprefactor_nonneg :
      0 ≤ (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by
    positivity
  have hpow_exp :
      ρ ^ (k - 1) ≤
        Real.exp
          (-(Real.sqrt (σ₃ : ℝ) * (k - 1 : ℝ)) /
            ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) := by
    simpa [Nat.cast_sub hk] using
      (contraction_pow_le_exp (σ₃ := σ₃) (L₃ := L₃) (k - 1))
  -- Combine the geometric recurrence with the exponential majorant for `ρ ^ (k - 1)`.
  calc
    (f (x k) - f xStar) ≤ ρ ^ (k - 1) * (f (x 1) - f xStar) :=
      gap_le_geometric hgap hdescent hk
    _ ≤ ρ ^ (k - 1) * (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hinit' (by dsimp [ρ]; positivity)
    _ ≤ Real.exp
          (-(Real.sqrt (σ₃ : ℝ) * (k - 1 : ℝ)) /
            ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
          (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) := by
      exact mul_le_mul_of_nonneg_right hpow_exp hprefactor_nonneg

/-- For `A ≥ 0` and `ε > 0`, a logarithmic lower bound on the number `n` of
steps ensures that `A * exp (-√σ₃ n / (2 √L₃ + √σ₃)) ≤ ε`, including at `A = 0`. -/
lemma exp_mul_le_of_log_bound
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) {n : ℕ}
    (hlog :
      (((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) * Real.log (A / ε) ≤
        (n : ℝ) * Real.sqrt (σ₃ : ℝ))) :
    Real.exp
        (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) /
          ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
      A ≤ ε := by
  let d : ℝ := (2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)
  have hL₃_nonzero : (L₃ : ℝ) ≠ 0 := by
    exact NNReal.coe_ne_zero.2 (Units.ne_zero L₃)
  have hL₃_pos : 0 < (L₃ : ℝ) := by
    exact lt_of_le_of_ne (by positivity) hL₃_nonzero.symm
  have hsqrtL_pos : 0 < Real.sqrt (L₃ : ℝ) := Real.sqrt_pos.2 hL₃_pos
  have hd_pos : 0 < d := by
    dsimp [d]
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hsqrtL_pos) (by positivity)
  by_cases hA_zero : A = 0
  · -- The degenerate prefactor vanishes immediately.
    simp [hA_zero, hε.le]
  have hA_ne : 0 ≠ A := by
    simpa [eq_comm] using hA_zero
  have hA_pos : 0 < A := lt_of_le_of_ne hA hA_ne
  have hlog_div :
      Real.log (A / ε) ≤ ((n : ℝ) * Real.sqrt (σ₃ : ℝ)) / d := by
    exact (le_div_iff₀ hd_pos).2 (by
      simpa [d, mul_comm, mul_left_comm, mul_assoc] using hlog)
  have hneg :
      -(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) / d ≤ -Real.log (A / ε) := by
    have hneg' := neg_le_neg hlog_div
    simpa [d, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hneg'
  have hratio_pos : 0 < A / ε := div_pos hA_pos hε
  have hexp :
      Real.exp (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) / d) ≤ ε / A := by
    calc
      Real.exp (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) / d) ≤ Real.exp (-Real.log (A / ε)) := by
        exact Real.exp_le_exp_of_le hneg
      _ = ε / A := by
        rw [Real.exp_neg, Real.exp_log hratio_pos]
        field_simp [hA_pos.ne', hε.ne']
  -- Multiply the scalar exponential bound by `A` to recover the target inequality.
  calc
    Real.exp (-(Real.sqrt (σ₃ : ℝ) * (n : ℝ)) / d) * A ≤ (ε / A) * A := by
      exact mul_le_mul_of_nonneg_right hexp hA
    _ = ε := by
      field_simp [hA_pos.ne']

/-- The global gradient-gap and descent estimates, the initial cubic gap bound,
and `‖x₀ - xStar‖ ≤ D` give objective accuracy `ε > 0` at `k ≥ 1` when
`(2 √L₃ + √σ₃) log ((L₃ / 3) D³ / ε) ≤ (k - 1) √σ₃`. -/
theorem gap_le_of_iteration_budget
    (hgap :
      ∀ z : E,
        (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f z - f xStar) ≤
          (2 : ℝ) * Real.rpow ‖∇ f z‖ (3 / 2 : ℝ))
    (hdescent :
      ∀ k : ℕ,
        Real.rpow ‖∇ f (x (k + 1))‖ (3 / 2 : ℝ) ≤
          (3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))
    (hinit :
      (3 : ℝ) * (f (x 1) - f xStar) ≤ (L₃ : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ))
    {D ε : ℝ}
    (hD : ‖x 0 - xStar‖ ≤ D)
    (hε : 0 < ε)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hk_bound :
      (((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) *
          Real.log ((((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) / ε) ≤
        (k - 1 : ℝ) * Real.sqrt (σ₃ : ℝ))) :
    (f (x k) - f xStar) ≤ ε := by
  have hD_nonneg : 0 ≤ D := le_trans (norm_nonneg (x 0 - xStar)) hD
  have hpow_le : ‖x 0 - xStar‖ ^ (3 : ℕ) ≤ D ^ (3 : ℕ) := by
    exact pow_le_pow_left₀ (norm_nonneg (x 0 - xStar)) hD 3
  have hprefactor_le :
      (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) ≤
        (((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hA_nonneg : 0 ≤ (((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) := by
    positivity
  have hk_bound' :
      (((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) *
          Real.log ((((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) / ε) ≤
        ((k - 1 : ℕ) : ℝ) * Real.sqrt (σ₃ : ℝ)) := by
    simpa [Nat.cast_sub hk, mul_comm, mul_left_comm, mul_assoc] using hk_bound
  have hclose :
      Real.exp
          (-(Real.sqrt (σ₃ : ℝ) * (((k - 1 : ℕ) : ℝ))) /
            ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
        (((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) ≤ ε :=
    exp_mul_le_of_log_bound
      (σ₃ := σ₃) (L₃ := L₃) (n := k - 1) hA_nonneg hε hk_bound'
  have hexp_nonneg :
      0 ≤
        Real.exp
          (-(Real.sqrt (σ₃ : ℝ) * (k - 1 : ℝ)) /
            ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) := by
    positivity
  -- Replace the initial norm factor by `D` and then invoke the scalar log-to-exp estimate.
  calc
    (f (x k) - f xStar) ≤
        Real.exp
            (-(Real.sqrt (σ₃ : ℝ) * (k - 1 : ℝ)) /
              ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
          (((L₃ : ℝ) / 3 : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ)) :=
      gap_le_exponential hgap hdescent hinit hk
    _ ≤
        Real.exp
            (-(Real.sqrt (σ₃ : ℝ) * (k - 1 : ℝ)) /
              ((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ))) *
          (((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hprefactor_le hexp_nonneg
    _ ≤ ε := by
      simpa [Nat.cast_sub hk] using hclose

section FiniteWindow

variable {m T : ℕ} {L3 D : NNReal}

/-- For a positive Hessian-Lipschitz constant, the `3 / 2` real power of
`L₃` splits into the linear factor times the square root factor. -/
private lemma rpow_three_halves_eq_mul_sqrt
    (hL3 : 0 < (L3 : ℝ)) :
    Real.rpow (L3 : ℝ) (3 / 2 : ℝ) = (L3 : ℝ) * Real.sqrt (L3 : ℝ) := by
  -- Rewrite `3 / 2` as `1 + 1 / 2` so that the square-root factor appears explicitly.
  calc
    Real.rpow (L3 : ℝ) (3 / 2 : ℝ) = Real.rpow (L3 : ℝ) ((1 : ℝ) + 1 / 2) := by norm_num
    _ = Real.rpow (L3 : ℝ) (1 : ℝ) * Real.rpow (L3 : ℝ) (1 / 2 : ℝ) := by
      simpa using Real.rpow_add hL3 (1 : ℝ) (1 / 2 : ℝ)
    _ = (L3 : ℝ) * Real.rpow (L3 : ℝ) (1 / 2 : ℝ) := by
      simp [Real.rpow_one]
    _ = (L3 : ℝ) * Real.sqrt (L3 : ℝ) := by
      simp [Real.sqrt_eq_rpow]

/-- If the reference value is at most the terminal value, a bound on the gap to the reference
bounds the drop to the terminal value. A lower bound `c * s` on that drop gives `s ≤ B / c`
when the gap is at most `B` and `c > 0`. -/
private lemma le_div_of_gap_and_drop {a b r B c s : ℝ}
    (href : r ≤ b) (hgap : a - r ≤ B) (hdrop : c * s ≤ a - b) (hc : 0 < c) :
    s ≤ B / c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm s c]
  exact hdrop.trans ((sub_le_sub_left href a).trans hgap)

/-- The even-index gap estimate and terminal drop bound control the `3 / 2` power of the
minimum gradient norm on the window `1 ≤ i ≤ T`. -/
private lemma minGradientNorm_rpow_le_of_gap_and_drop
    (h1T : 1 ≤ T)
    (hL3 : 0 < (L3 : ℝ))
    (hxStarT : f xStar ≤ f (x T))
    (heven_gap :
      f (x (2 * m)) - f xStar ≤
        (9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ)))
    (hterminal_drop :
      f (x (2 * m)) - f (x T) ≥
        ((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ)) :
    Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ) ≤
      ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
        (4 * (m + 2 : ℝ) ^ (3 : ℕ)) := by
  have hsqrt_pos : 0 < Real.sqrt (L3 : ℝ) := Real.sqrt_pos.2 hL3
  have hcoeff_pos : 0 < ((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ))) := by
    positivity
  have hdiv :
      Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ) ≤
        ((9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ))) /
          (((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ)))) :=
    le_div_of_gap_and_drop hxStarT heven_gap hterminal_drop hcoeff_pos
  have hquotient :
      ((9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ))) /
          (((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ)))) =
        ((27 : ℝ) * (L3 : ℝ) * Real.sqrt (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)) := by
    field_simp [hsqrt_pos.ne', show ((m + 2 : ℝ)) ≠ 0 by positivity]
    ring
  -- Normalize the quotient and then package `L₃ * sqrt L₃` back into `L₃^(3 / 2)`.
  rw [hquotient] at hdiv
  calc
    Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ) ≤
        ((27 : ℝ) * (L3 : ℝ) * Real.sqrt (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)) := hdiv
    _ =
        ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)) := by
      have hrewrite :
          ((27 : ℝ) * (L3 : ℝ) * Real.sqrt (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
              (4 * (m + 2 : ℝ) ^ (3 : ℕ)) =
            ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
              (4 * (m + 2 : ℝ) ^ (3 : ℕ)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          congrArg
            (fun t : ℝ ↦
              ((27 : ℝ) * t * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
            (rpow_three_halves_eq_mul_sqrt (L3 := L3) hL3).symm
      exact hrewrite

-- Proof sketch: combine the upper bound on `f (x (2 * m)) - f xStar` with the lower bound on
-- `f (x (2 * m)) - f (x T)` and the direct comparison `f xStar ≤ f (x T)`. This yields an upper
-- bound on `Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2)`, after which one raises both sides to the
-- power `2 / 3`.
/-- The even-index objective gap and terminal descent estimates, together with
`f xStar ≤ f (x T)` and `0 < L3`, bound the minimum gradient norm on `1 ≤ i ≤ T` by
`(27 L3^(3/2) D^3 / (4 (m + 2)^3))^(2/3)`, where `D` is a nonnegative radius. -/
theorem minGradientNorm_le_of_gap_and_drop
    (h1T : 1 ≤ T)
    (hL3 : 0 < (L3 : ℝ))
    (hxStarT : f xStar ≤ f (x T))
    (heven_gap :
      f (x (2 * m)) - f xStar ≤
        (9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ)))
    (hterminal_drop :
      f (x (2 * m)) - f (x T) ≥
        ((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ)) :
    minGradientNormAlongIterates f x 1 T h1T ≤
      Real.rpow
        (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
        (2 / 3 : ℝ) := by
  have hg_nonneg : 0 ≤ minGradientNormAlongIterates f x 1 T h1T :=
    minGradientNormAlongIterates.nonneg f x h1T
  have hrpow_bound :
      Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ) ≤
        ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)) :=
    minGradientNorm_rpow_le_of_gap_and_drop
      (f := f) (x := x) (xStar := xStar) (m := m) (T := T) (L3 := L3) (D := D) h1T
      hL3 hxStarT heven_gap hterminal_drop
  have hraised :
      Real.rpow (Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ)) (2 / 3 : ℝ) ≤
        Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
            (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
          (2 / 3 : ℝ) := by
    -- Raise the already-proved `3 / 2`-power inequality to the reciprocal exponent `2 / 3`.
    exact Real.rpow_le_rpow (Real.rpow_nonneg hg_nonneg _) hrpow_bound (by norm_num)
  calc
    minGradientNormAlongIterates f x 1 T h1T = Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (1 : ℝ) := by
      simp
    _ = Real.rpow (Real.rpow (minGradientNormAlongIterates f x 1 T h1T) (3 / 2 : ℝ)) (2 / 3 : ℝ) := by
      -- Collapse the reciprocal exponents to recover the sampled minimum itself.
      simpa [show ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = 1 by norm_num] using
        (Real.rpow_mul hg_nonneg (3 / 2 : ℝ) (2 / 3 : ℝ))
    _ ≤
        Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
            (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
          (2 / 3 : ℝ) := hraised

/-- When `T = 3m + 2`, the finite-window coefficient to the power `2 / 3` equals
`3^4 L3 D^2 / (2^(4/3) (T + 4)^2)`. -/
private lemma gradientNorm_rate_eq_of_three_mul_add_two
    (hT : T = 3 * m + 2) :
    Real.rpow
        (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
        (2 / 3 : ℝ) =
      ((3 : ℝ) ^ (4 : ℕ) * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
        (Real.rpow 2 (4 / 3 : ℝ) * (T + 4 : ℝ) ^ (2 : ℕ)) := by
  have hL3_nonneg : 0 ≤ (L3 : ℝ) := by exact_mod_cast L3.2
  have hD_nonneg : 0 ≤ (D : ℝ) := by exact_mod_cast D.2
  have hm2_nonneg : 0 ≤ (m + 2 : ℝ) := by positivity
  have hL3_rpow_nonneg : 0 ≤ Real.rpow (L3 : ℝ) (3 / 2 : ℝ) :=
    Real.rpow_nonneg hL3_nonneg _
  have hnum_first :
      Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) * (D : ℝ) ^ (3 : ℕ))
          (2 / 3 : ℝ) =
        Real.rpow ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) *
          Real.rpow ((D : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) := by
    simpa using
      (Real.mul_rpow
        (x := (27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ))
        (y := (D : ℝ) ^ (3 : ℕ))
        (z := (2 / 3 : ℝ))
        (by positivity)
        (by positivity))
  have hnum_second :
      Real.rpow ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) =
        Real.rpow (27 : ℝ) (2 / 3 : ℝ) *
          Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) := by
    simpa using
      (Real.mul_rpow
        (x := (27 : ℝ))
        (y := Real.rpow (L3 : ℝ) (3 / 2 : ℝ))
        (z := (2 / 3 : ℝ))
        (by positivity)
        hL3_rpow_nonneg)
  have hnum :
      Real.rpow
          ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ))
          (2 / 3 : ℝ) =
        Real.rpow (27 : ℝ) (2 / 3 : ℝ) *
          Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) *
          Real.rpow ((D : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) := by
    -- Split the numerator into three nonnegative factors before simplifying each exponent.
    rw [show ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) =
        (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) * (D : ℝ) ^ (3 : ℕ)) by ring]
    rw [hnum_first, hnum_second]
  have hden :
      Real.rpow (4 * (m + 2 : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) =
        Real.rpow 4 (2 / 3 : ℝ) *
          Real.rpow ((m + 2 : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) := by
    -- Split the denominator into the constant factor and the cubic window length.
    simpa using
      (Real.mul_rpow
        (x := (4 : ℝ))
        (y := (m + 2 : ℝ) ^ (3 : ℕ))
        (z := (2 / 3 : ℝ))
        (by positivity)
        (by positivity))
  have h27 :
      Real.rpow (27 : ℝ) (2 / 3 : ℝ) = 9 := by
    have h27pow : (27 : ℝ) = Real.rpow (3 : ℝ) (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
    calc
      Real.rpow (27 : ℝ) (2 / 3 : ℝ) =
          Real.rpow (Real.rpow (3 : ℝ) (3 : ℝ)) (2 / 3 : ℝ) := by
        rw [h27pow]
      _ = Real.rpow (3 : ℝ) ((3 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul (by positivity : 0 ≤ (3 : ℝ)) (3 : ℝ) (2 / 3 : ℝ)).symm
      _ = 9 := by
        norm_num [Real.rpow_natCast]
  have hL3_collapse :
      Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) = (L3 : ℝ) := by
    calc
      Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) =
          Real.rpow (L3 : ℝ) ((3 / 2 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul hL3_nonneg (3 / 2 : ℝ) (2 / 3 : ℝ)).symm
      _ = (L3 : ℝ) := by
        norm_num [Real.rpow_one]
  have hD_collapse :
      Real.rpow ((D : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) = (D : ℝ) ^ (2 : ℕ) := by
    have hDpow : (D : ℝ) ^ (3 : ℕ) = Real.rpow (D : ℝ) (3 : ℝ) := by
      simp
    calc
      Real.rpow ((D : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) =
          Real.rpow (Real.rpow (D : ℝ) (3 : ℝ)) (2 / 3 : ℝ) := by
        rw [hDpow]
      _ = Real.rpow (D : ℝ) ((3 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul hD_nonneg (3 : ℝ) (2 / 3 : ℝ)).symm
      _ = (D : ℝ) ^ (2 : ℕ) := by
        norm_num [Real.rpow_natCast]
  have h4 :
      Real.rpow 4 (2 / 3 : ℝ) = Real.rpow 2 (4 / 3 : ℝ) := by
    have h4pow : (4 : ℝ) = Real.rpow (2 : ℝ) (2 : ℝ) := by
      norm_num [Real.rpow_natCast]
    calc
      Real.rpow 4 (2 / 3 : ℝ) = Real.rpow (Real.rpow 2 (2 : ℝ)) (2 / 3 : ℝ) := by
        rw [h4pow]
      _ = Real.rpow 2 ((2 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ)) (2 : ℝ) (2 / 3 : ℝ)).symm
      _ = Real.rpow 2 (4 / 3 : ℝ) := by norm_num
  have hm2_collapse :
      Real.rpow ((m + 2 : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) = (m + 2 : ℝ) ^ (2 : ℕ) := by
    have hm2pow : (m + 2 : ℝ) ^ (3 : ℕ) = Real.rpow (m + 2 : ℝ) (3 : ℝ) := by
      simp
    calc
      Real.rpow ((m + 2 : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) =
          Real.rpow (Real.rpow (m + 2 : ℝ) (3 : ℝ)) (2 / 3 : ℝ) := by
        rw [hm2pow]
      _ = Real.rpow (m + 2 : ℝ) ((3 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul hm2_nonneg (3 : ℝ) (2 / 3 : ℝ)).symm
      _ = (m + 2 : ℝ) ^ (2 : ℕ) := by
        norm_num [Real.rpow_natCast]
  have hmain_rewrite :
      Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
            (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
          (2 / 3 : ℝ) =
        (9 * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
          (Real.rpow 2 (4 / 3 : ℝ) * (m + 2 : ℝ) ^ (2 : ℕ)) := by
    -- Route correction: expose the quotient first, then simplify each `rpow` factor separately.
    calc
      Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
            (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
          (2 / 3 : ℝ) =
          Real.rpow
              ((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ))
              (2 / 3 : ℝ) /
            Real.rpow (4 * (m + 2 : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ) := by
        simpa using
            (Real.div_rpow
            (x := (27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ))
            (y := 4 * (m + 2 : ℝ) ^ (3 : ℕ))
            (by positivity)
            (by positivity)
            (2 / 3 : ℝ))
      _ =
          (Real.rpow (27 : ℝ) (2 / 3 : ℝ) *
              Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) *
              Real.rpow ((D : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ)) /
            (Real.rpow 4 (2 / 3 : ℝ) *
              Real.rpow ((m + 2 : ℝ) ^ (3 : ℕ)) (2 / 3 : ℝ)) := by
        rw [hnum, hden]
      _ =
          (9 * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
            (Real.rpow 2 (4 / 3 : ℝ) * (m + 2 : ℝ) ^ (2 : ℕ)) := by
        rw [h27, hL3_collapse, hD_collapse, h4, hm2_collapse]
  have hT_real : (T : ℝ) = 3 * (m : ℝ) + 2 := by
    exact_mod_cast hT
  have hT_shift : (T + 4 : ℝ) = 3 * (m + 2 : ℝ) := by
    -- Rewrite the explicit time parameter in terms of `m + 2`.
    calc
      (T + 4 : ℝ) = (T : ℝ) + 4 := by norm_num
      _ = (3 * (m : ℝ) + 2) + 4 := by rw [hT_real]
      _ = 3 * (m + 2 : ℝ) := by ring
  have hwindow_square : (T + 4 : ℝ) ^ (2 : ℕ) = (3 : ℝ) ^ (2 : ℕ) * (m + 2 : ℝ) ^ (2 : ℕ) := by
    rw [hT_shift, mul_pow]
  calc
    Real.rpow
        (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
        (2 / 3 : ℝ) =
        (9 * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
          (Real.rpow 2 (4 / 3 : ℝ) * (m + 2 : ℝ) ^ (2 : ℕ)) := hmain_rewrite
    _ = ((3 : ℝ) ^ (4 : ℕ) * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
          (Real.rpow 2 (4 / 3 : ℝ) * (T + 4 : ℝ) ^ (2 : ℕ)) := by
      rw [hwindow_square]
      field_simp [show Real.rpow 2 (4 / 3 : ℝ) ≠ 0 by
        exact (Real.rpow_pos_of_pos (by positivity : 0 < (2 : ℝ)) (4 / 3 : ℝ)).ne',
        show ((m + 2 : ℝ)) ≠ 0 by positivity]
      ring

/-- For `T = 3m + 2`, the even-index gap and terminal drop estimates bound the minimum
gradient norm on `1 ≤ i ≤ T` by `3^4 L3 D^2 / (2^(4/3) (T + 4)^2)`, provided
`0 < L3` and `f xStar ≤ f (x T)`, as holds when `xStar` is a global minimizer. -/
theorem minGradientNorm_le_inverse_square_of_gap_and_drop
    (hT : T = 3 * m + 2)
    (hL3 : 0 < (L3 : ℝ))
    (hxStarT : f xStar ≤ f (x T))
    (heven_gap :
      f (x (2 * m)) - f xStar ≤
        (9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ)))
    (hterminal_drop :
      f (x (2 * m)) - f (x T) ≥
        ((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 T (by omega)) (3 / 2 : ℝ)) :
    minGradientNormAlongIterates f x 1 T (by omega) ≤
      ((3 : ℝ) ^ (4 : ℕ) * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
        (Real.rpow 2 (4 / 3 : ℝ) * (T + 4 : ℝ) ^ (2 : ℕ)) := by
  have h1T : 1 ≤ T := by omega
  have hintermediate :
      minGradientNormAlongIterates f x 1 T h1T ≤
        Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
            (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
          (2 / 3 : ℝ) :=
    minGradientNorm_le_of_gap_and_drop
      (f := f) (x := x) (xStar := xStar) (m := m) (T := T) (L3 := L3) (D := D)
      h1T hL3 hxStarT heven_gap hterminal_drop
  -- Finish by substituting the specialized relation between `T` and `m`.
  calc
    minGradientNormAlongIterates f x 1 T h1T ≤
        Real.rpow
          (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
            (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
          (2 / 3 : ℝ) := hintermediate
    _ =
        ((3 : ℝ) ^ (4 : ℕ) * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
          (Real.rpow 2 (4 / 3 : ℝ) * (T + 4 : ℝ) ^ (2 : ℕ)) :=
        gradientNorm_rate_eq_of_three_mul_add_two
          (L3 := L3) (D := D) hT

variable {x0 : E}

/-- The gap at step `3m` and descent through step `4m` bound the `3 / 2` power of the
minimum gradient norm over `1 ≤ i ≤ 4m`, provided `m ≥ 1`, `L3 > 0`, and
`f xStar ≤ f (x (4 * m))`. -/
private lemma minGradientNorm_rpow_le_four_mul_window_bound
    (hm : 1 ≤ m)
    (hL3 : 0 < (L3 : ℝ))
    (hxStar4m : f xStar ≤ f (x (4 * m)))
    (hgap :
      f (x (3 * m)) - f xStar ≤
        (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
    (hdrop :
      f (x (3 * m)) - f (x (4 * m)) ≥
        ((m : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ)) :
    Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ) ≤
      ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
        ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))) := by
  have hsqrt_pos : 0 < Real.sqrt (L3 : ℝ) := Real.sqrt_pos.2 hL3
  have hm_pos : 0 < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hm
  have hcoeff_pos : 0 < ((m : ℝ) / (3 * Real.sqrt (L3 : ℝ))) := by
    positivity
  have hdiv :
      Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ) ≤
        ((8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))) /
          (((m : ℝ) / (3 * Real.sqrt (L3 : ℝ)))) :=
    le_div_of_gap_and_drop hxStar4m hgap hdrop hcoeff_pos
  have hquotient :
      ((8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))) /
          (((m : ℝ) / (3 * Real.sqrt (L3 : ℝ)))) =
        ((8 : ℝ) * (L3 : ℝ) * Real.sqrt (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)) := by
    -- Normalize the quotient so the factor `L₃ * sqrt L₃` can be repackaged as `L₃^(3/2)`.
    field_simp [hsqrt_pos.ne', hm_pos.ne',
      show ((3 * m : ℝ)) ≠ 0 by positivity,
      show (((3 * m : ℝ) + 1)) ≠ 0 by positivity,
      show (((3 * m : ℝ) + 2)) ≠ 0 by positivity]
  rw [hquotient] at hdiv
  calc
    Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ) ≤
        ((8 : ℝ) * (L3 : ℝ) * Real.sqrt (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)) := hdiv
    _ =
        ((8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        congrArg
          (fun t : ℝ ↦
            ((8 : ℝ) * t * ‖x0 - xStar‖ ^ (3 : ℕ)) /
              ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
          (rpow_three_halves_eq_mul_sqrt (L3 := L3) hL3).symm

-- Proof sketch: the comparison `hxStar4m : f xStar ≤ f (x (4m))` gives
-- `f (x (3m)) - f (x (4m)) ≤ f (x (3m)) - f xStar`. Combine the assumed upper and
-- lower bounds, using `hL3 : 0 < (L3 : ℝ)` for the square-root and `rpow` manipulations, to get
-- an estimate on `Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2)`, then raise both sides to the power `2 / 3`.
/-- For `m ≥ 1` and `L3 > 0`, the gap at step `3m`, the descent estimate from step `3m`
to step `4m`, and the comparison `f xStar ≤ f (x (4 * m))` bound the minimum gradient
norm over `1 ≤ i ≤ 4m` by `(8 L3^(3/2) R₀^3 / (m² (3m + 1) (3m + 2)))^(2/3)`,
where `R₀ = ‖x0 - xStar‖`. -/
theorem minGradientNorm_le_four_mul_window_intermediate_bound
    (hm : 1 ≤ m)
    (hL3 : 0 < (L3 : ℝ))
    (hxStar4m : f xStar ≤ f (x (4 * m)))
    (hgap :
      f (x (3 * m)) - f xStar ≤
        (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
    (hdrop :
      f (x (3 * m)) - f (x (4 * m)) ≥
        ((m : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ)) :
    minGradientNormAlongIterates f x 1 (4 * m) (by omega) ≤
      Real.rpow
        ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
        (2 / 3 : ℝ) := by
  have hg_nonneg : 0 ≤ minGradientNormAlongIterates f x 1 (4 * m) (by omega) :=
    minGradientNormAlongIterates.nonneg f x (by omega)
  have hrpow_bound :
      Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ) ≤
        ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))) :=
    minGradientNorm_rpow_le_four_mul_window_bound
      (f := f) (x := x) (x0 := x0) (xStar := xStar) (m := m) hm
      hL3 hxStar4m hgap hdrop
  have hraised :
      Real.rpow (Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ))
          (2 / 3 : ℝ) ≤
        Real.rpow
          ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
          (2 / 3 : ℝ) := by
    -- Raise the `3 / 2`-power inequality to the reciprocal exponent `2 / 3`.
    exact Real.rpow_le_rpow (Real.rpow_nonneg hg_nonneg _) hrpow_bound (by norm_num)
  -- Collapse the reciprocal exponents to recover the sampled minimum itself.
  calc
    minGradientNormAlongIterates f x 1 (4 * m) (by omega) =
        Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (1 : ℝ) := by simp
    _ = Real.rpow (Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ))
          (2 / 3 : ℝ) := by
      simpa [show ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = 1 by norm_num] using
        (Real.rpow_mul hg_nonneg (3 / 2 : ℝ) (2 / 3 : ℝ))
    _ ≤
        Real.rpow
          ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
          (2 / 3 : ℝ) := hraised

/-- For `m ≥ 1` and `L3 > 0`, bounding `m² (3m + 1) (3m + 2)` below by `m⁴` gives
`(8 L3^(3/2) R₀^3 / (m² (3m + 1) (3m + 2)))^(2/3) ≤ 2^8 L3 R₀² / (4m)^(8/3)`,
where `R₀ = ‖x0 - xStar‖`. -/
private lemma four_mul_window_intermediate_bound_le_rate
    (hm : 1 ≤ m)
    (hL3 : 0 < (L3 : ℝ)) :
    Real.rpow
        ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
        (2 / 3 : ℝ) ≤
      ((2 : ℝ) ^ (8 : ℕ) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        Real.rpow (4 * m : ℝ) (8 / 3 : ℝ) := by
  have hL3_nonneg : 0 ≤ (L3 : ℝ) := hL3.le
  have hnorm_nonneg : 0 ≤ ‖x0 - xStar‖ := norm_nonneg _
  have hm_nonneg : 0 ≤ (m : ℝ) := by
    positivity
  have hm_pos : 0 < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hm
  have hL3_rpow_nonneg : 0 ≤ Real.rpow (L3 : ℝ) (3 / 2 : ℝ) :=
    Real.rpow_nonneg hL3_nonneg _
  have hnum_first :
      Real.rpow
          (((8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) * ‖x0 - xStar‖ ^ (3 : ℕ))
          (2 / 3 : ℝ) =
        Real.rpow ((8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) *
          Real.rpow (‖x0 - xStar‖ ^ (3 : ℕ)) (2 / 3 : ℝ) := by
    -- Split the numerator into the scalar factor and the cubic norm factor.
    simpa using
      (Real.mul_rpow
        (x := (8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ))
        (y := ‖x0 - xStar‖ ^ (3 : ℕ))
        (z := (2 / 3 : ℝ))
        (by positivity : 0 ≤ (8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ))
        (by positivity : 0 ≤ ‖x0 - xStar‖ ^ (3 : ℕ)))
  have hnum_second :
      Real.rpow ((8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) =
        Real.rpow (8 : ℝ) (2 / 3 : ℝ) *
          Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) := by
    -- Split the remaining scalar factor so each exponent can be simplified separately.
    simpa using
      (Real.mul_rpow
        (x := (8 : ℝ))
        (y := Real.rpow (L3 : ℝ) (3 / 2 : ℝ))
        (z := (2 / 3 : ℝ))
        (by positivity)
        hL3_rpow_nonneg)
  have hnum :
      Real.rpow
          ((8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ))
          (2 / 3 : ℝ) =
        Real.rpow (8 : ℝ) (2 / 3 : ℝ) *
          Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) *
          Real.rpow (‖x0 - xStar‖ ^ (3 : ℕ)) (2 / 3 : ℝ) := by
    -- Associate the triple product into a two-step `mul_rpow` decomposition.
    rw [hnum_first, hnum_second]
  have h8 :
      Real.rpow (8 : ℝ) (2 / 3 : ℝ) = 4 := by
    have h8pow : (8 : ℝ) = Real.rpow (2 : ℝ) (3 : ℝ) := by
      norm_num [Real.rpow_ofNat]
    calc
      Real.rpow (8 : ℝ) (2 / 3 : ℝ) =
          Real.rpow (Real.rpow (2 : ℝ) (3 : ℝ)) (2 / 3 : ℝ) := by
        rw [h8pow]
      _ = Real.rpow (2 : ℝ) ((3 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ)) (3 : ℝ) (2 / 3 : ℝ)).symm
      _ = 4 := by
        norm_num [Real.rpow_ofNat]
  have hL3_collapse :
      Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) = (L3 : ℝ) := by
    -- Collapse the reciprocal exponents on `L₃`.
    calc
      Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) =
          Real.rpow (L3 : ℝ) ((3 / 2 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul hL3_nonneg (3 / 2 : ℝ) (2 / 3 : ℝ)).symm
      _ = (L3 : ℝ) := by
        norm_num [Real.rpow_one]
  have hnorm_collapse :
      Real.rpow (‖x0 - xStar‖ ^ (3 : ℕ)) (2 / 3 : ℝ) =
        ‖x0 - xStar‖ ^ (2 : ℕ) := by
    -- Collapse the reciprocal exponents on the cubic norm factor.
    have hnorm_pow : ‖x0 - xStar‖ ^ (3 : ℕ) = Real.rpow ‖x0 - xStar‖ (3 : ℝ) := by
      simp
    calc
      Real.rpow (‖x0 - xStar‖ ^ (3 : ℕ)) (2 / 3 : ℝ) =
          Real.rpow (Real.rpow ‖x0 - xStar‖ (3 : ℝ)) (2 / 3 : ℝ) := by
        rw [hnorm_pow]
      _ = Real.rpow ‖x0 - xStar‖ ((3 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul hnorm_nonneg (3 : ℝ) (2 / 3 : ℝ)).symm
      _ = ‖x0 - xStar‖ ^ (2 : ℕ) := by
        norm_num [Real.rpow_ofNat]
  have hmainRewrite :
      Real.rpow
          ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
          (2 / 3 : ℝ) =
        (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
            (2 / 3 : ℝ) := by
    -- Rewrite the intermediate bound as a simple numerator over a single `rpow` denominator.
    calc
      Real.rpow
          ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
          (2 / 3 : ℝ) =
          Real.rpow
              ((8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ))
              (2 / 3 : ℝ) /
            Real.rpow
              ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
              (2 / 3 : ℝ) := by
        simpa using
          (Real.div_rpow
            (x := (8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ))
            (y := (m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
            (by positivity : 0 ≤ (8 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) *
              ‖x0 - xStar‖ ^ (3 : ℕ))
            (by positivity : 0 ≤
              (m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
            (2 / 3 : ℝ))
      _ =
          (Real.rpow (8 : ℝ) (2 / 3 : ℝ) *
              Real.rpow (Real.rpow (L3 : ℝ) (3 / 2 : ℝ)) (2 / 3 : ℝ) *
              Real.rpow (‖x0 - xStar‖ ^ (3 : ℕ)) (2 / 3 : ℝ)) /
            Real.rpow
              ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
              (2 / 3 : ℝ) := by
        rw [hnum]
      _ =
          (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            Real.rpow
              ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
              (2 / 3 : ℝ) := by
        rw [h8, hL3_collapse, hnorm_collapse]
  have hlinear_one : (m : ℝ) ≤ (3 * m : ℝ) + 1 := by
    nlinarith
  have hlinear_two : (m : ℝ) ≤ (3 * m : ℝ) + 2 := by
    nlinarith
  have hden_ge :
      (m : ℝ) ^ (4 : ℕ) ≤
        (m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2) := by
    -- The quadratic-linear denominator dominates the crude lower bound `m⁴`.
    have hmul :
        (m : ℝ) * (m : ℝ) ≤ ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2) := by
      exact mul_le_mul hlinear_one hlinear_two (by positivity) (by positivity)
    calc
      (m : ℝ) ^ (4 : ℕ) = (m : ℝ) ^ (2 : ℕ) * ((m : ℝ) * (m : ℝ)) := by
        ring
      _ ≤ (m : ℝ) ^ (2 : ℕ) * (((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)) := by
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2) := by
        ring
  have hden_rpow :
      Real.rpow ((m : ℝ) ^ (4 : ℕ)) (2 / 3 : ℝ) ≤
        Real.rpow
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
          (2 / 3 : ℝ) := by
    exact Real.rpow_le_rpow (by positivity) hden_ge (by norm_num)
  have hm4_rpow_pos : 0 <
      Real.rpow ((m : ℝ) ^ (4 : ℕ)) (2 / 3 : ℝ) := by
    exact Real.rpow_pos_of_pos (by positivity : 0 < (m : ℝ) ^ (4 : ℕ)) _
  have hboundToM :
      (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
            (2 / 3 : ℝ) ≤
        (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow ((m : ℝ) ^ (4 : ℕ)) (2 / 3 : ℝ) := by
    -- Replace the true denominator by the weaker but simpler lower bound `m⁴`.
    exact div_le_div_of_nonneg_left (by positivity) hm4_rpow_pos hden_rpow
  have hm_collapse :
      Real.rpow ((m : ℝ) ^ (4 : ℕ)) (2 / 3 : ℝ) =
        Real.rpow (m : ℝ) (8 / 3 : ℝ) := by
    -- Collapse the exponents on `m⁴`.
    have hm_pow : (m : ℝ) ^ (4 : ℕ) = Real.rpow (m : ℝ) (4 : ℝ) := by
      simp
    calc
      Real.rpow ((m : ℝ) ^ (4 : ℕ)) (2 / 3 : ℝ) =
          Real.rpow (Real.rpow (m : ℝ) (4 : ℝ)) (2 / 3 : ℝ) := by
        rw [hm_pow]
      _ = Real.rpow (m : ℝ) ((4 : ℝ) * (2 / 3 : ℝ)) := by
        simpa using (Real.rpow_mul hm_nonneg (4 : ℝ) (2 / 3 : ℝ)).symm
      _ = Real.rpow (m : ℝ) (8 / 3 : ℝ) := by
        norm_num
  have hconstMul :
      (4 : ℝ) * Real.rpow (4 : ℝ) (8 / 3 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by
    -- The displayed constant is intentionally loose, so it dominates the simplified numerator.
    have hsplit :
        Real.rpow (4 : ℝ) (8 / 3 : ℝ) =
          Real.rpow (4 : ℝ) (2 : ℝ) * Real.rpow (4 : ℝ) (2 / 3 : ℝ) := by
      simpa [show (8 / 3 : ℝ) = (2 : ℝ) + 2 / 3 by norm_num] using
        (Real.rpow_add (by positivity : 0 < (4 : ℝ)) (2 : ℝ) (2 / 3 : ℝ))
    calc
      (4 : ℝ) * Real.rpow (4 : ℝ) (8 / 3 : ℝ) =
          (4 : ℝ) * Real.rpow (4 : ℝ) (2 : ℝ) * Real.rpow (4 : ℝ) (2 / 3 : ℝ) := by
        rw [hsplit, mul_assoc]
      _ ≤ (4 : ℝ) * Real.rpow (4 : ℝ) (2 : ℝ) * (4 : ℝ) := by
        have hpow_le : Real.rpow (4 : ℝ) (2 / 3 : ℝ) ≤ (4 : ℝ) := by
          simpa [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le
              (by norm_num : (1 : ℝ) ≤ 4)
              (by norm_num : (2 / 3 : ℝ) ≤ 1))
        exact mul_le_mul_of_nonneg_left hpow_le
          (by norm_num [Real.rpow_ofNat] :
            0 ≤ (4 : ℝ) * Real.rpow (4 : ℝ) (2 : ℝ))
      _ = (2 : ℝ) ^ (8 : ℕ) := by
        norm_num [Real.rpow_ofNat]
  have hrpow4_pos : 0 < Real.rpow (4 : ℝ) (8 / 3 : ℝ) := by
    exact Real.rpow_pos_of_pos (by positivity : 0 < (4 : ℝ)) _
  have hconst :
      (4 : ℝ) ≤ ((2 : ℝ) ^ (8 : ℕ)) / Real.rpow (4 : ℝ) (8 / 3 : ℝ) := by
    -- Divide the constant comparison by the positive factor `4^(8/3)`.
    refine (le_div_iff₀ hrpow4_pos).2 ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using hconstMul
  have htargetFactor :
      ((2 : ℝ) ^ (8 : ℕ) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow (4 * m : ℝ) (8 / 3 : ℝ) =
        ((((2 : ℝ) ^ (8 : ℕ)) / Real.rpow (4 : ℝ) (8 / 3 : ℝ)) *
            (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow (m : ℝ) (8 / 3 : ℝ) := by
    -- Factor the explicit denominator into the constant piece `4^(8/3)` and the `m` piece.
    have hmul :
        Real.rpow (4 * m : ℝ) (8 / 3 : ℝ) =
          Real.rpow (4 : ℝ) (8 / 3 : ℝ) * Real.rpow (m : ℝ) (8 / 3 : ℝ) := by
      simpa [show (4 * m : ℝ) = (4 : ℝ) * (m : ℝ) by norm_num] using
        (Real.mul_rpow (x := (4 : ℝ)) (y := (m : ℝ)) (z := (8 / 3 : ℝ))
          (by positivity : 0 ≤ (4 : ℝ)) hm_nonneg)
    rw [hmul]
    field_simp [hrpow4_pos.ne', (Real.rpow_pos_of_pos hm_pos (8 / 3 : ℝ)).ne']
  have hnum_compare :
      4 * ((L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) ≤
        (((2 : ℝ) ^ (8 : ℕ)) / Real.rpow (4 : ℝ) (8 / 3 : ℝ)) *
          ((L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) := by
    -- Inflate the simplified constant from `4` to the displayed explicit constant.
    exact mul_le_mul_of_nonneg_right hconst (by positivity)
  calc
    Real.rpow
        ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
        (2 / 3 : ℝ) =
        (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2))
            (2 / 3 : ℝ) := hmainRewrite
    _ ≤
        (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow ((m : ℝ) ^ (4 : ℕ)) (2 / 3 : ℝ) := hboundToM
    _ =
        (4 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow (m : ℝ) (8 / 3 : ℝ) := by
      rw [hm_collapse]
    _ ≤
        ((((2 : ℝ) ^ (8 : ℕ)) / Real.rpow (4 : ℝ) (8 / 3 : ℝ)) *
            (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow (m : ℝ) (8 / 3 : ℝ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (div_le_div_of_nonneg_right hnum_compare (Real.rpow_nonneg hm_nonneg _))
    _ =
        ((2 : ℝ) ^ (8 : ℕ) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          Real.rpow (4 * m : ℝ) (8 / 3 : ℝ) := by
      rw [htargetFactor]

-- Proof sketch: apply `minGradientNorm_le_four_mul_window_intermediate_bound`, then use
-- `(3m + 1) (3m + 2) > 9 m²` to simplify the denominator and rewrite the result in terms of
-- `(4m)^(8/3)`.
/-- For `m ≥ 1` and `L3 > 0`, the gap at step `3m` and the descent estimate from step `3m`
to step `4m` bound the minimum gradient norm over `1 ≤ i ≤ 4m` by
`2^8 L3 ‖x0 - xStar‖² / (4m)^(8/3)`, provided `f xStar ≤ f (x (4 * m))`, as holds
when `xStar` is a global minimizer. -/
theorem minGradientNorm_le_four_mul_window_rate
    (hm : 1 ≤ m)
    (hL3 : 0 < (L3 : ℝ))
    (hxStar4m : f xStar ≤ f (x (4 * m)))
    (hgap :
      f (x (3 * m)) - f xStar ≤
        (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
    (hdrop :
      f (x (3 * m)) - f (x (4 * m)) ≥
        ((m : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ)) :
    minGradientNormAlongIterates f x 1 (4 * m) (by omega) ≤
      ((2 : ℝ) ^ (8 : ℕ) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        Real.rpow (4 * m : ℝ) (8 / 3 : ℝ) := by
  have hintermediate :
      minGradientNormAlongIterates f x 1 (4 * m) (by omega) ≤
        Real.rpow
          ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
            ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
          (2 / 3 : ℝ) :=
    minGradientNorm_le_four_mul_window_intermediate_bound
      (f := f) (x := x) (x0 := x0) (xStar := xStar) (m := m) hm
      hL3 hxStar4m hgap hdrop
  -- Chain the intermediate theorem with the scalar comparison helper.
  exact hintermediate.trans <|
    four_mul_window_intermediate_bound_le_rate
      (L3 := L3) (x0 := x0) (xStar := xStar) (m := m) hm hL3

end FiniteWindow

end CubicNewton
