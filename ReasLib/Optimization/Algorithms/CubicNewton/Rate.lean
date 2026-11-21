/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

end CubicNewton
