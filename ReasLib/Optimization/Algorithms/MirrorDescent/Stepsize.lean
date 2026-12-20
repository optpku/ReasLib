/-
Project repository: https://github.com/optpku/ReasLib
-/


/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.SpecialFunctions.HarmonicTail
public import ReasLib.Optimization.Algorithms.Stepsize.FixedIteration

/-!
# Stepsize schedules for mirror descent

The predefined diminishing schedule is proportional to `1 / √(k + 1)`.
The adaptive schedule uses the current subgradient norm, with a fallback to
the prescribed bound when that norm vanishes.

For a fixed horizon, the module specializes the uniform minimizer of the
stepsize bound to mirror descent and Mirror-C. It gives the resulting
constant stepsize, its positivity under positive parameters, and the
minimized value of the fixed-horizon bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

@[expose] public section

noncomputable section

universe u

section

/-- The predefined diminishing mirror-descent stepsize family
`t_k = √(2σ) / (L_f √(k + 1))`. -/
def mirror_descent_predefined_diminishing_stepsize (Lf σ : ℝ) : ℕ → ℝ :=
  fun k ↦ Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))

/-- Evaluating the predefined diminishing stepsize family at iteration `k` gives
`√(2σ) / (L_f √(k + 1))`. -/
@[simp] theorem mirror_descent_predefined_diminishing_stepsize_apply (Lf σ : ℝ) (k : ℕ) :
    mirror_descent_predefined_diminishing_stepsize Lf σ k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := rfl

namespace MirrorDescent

open ReasLib.Analysis.SpecialFunctions.HarmonicTail (inverseSqrtPrefixSum inverseSqrtPrefixSum_eq_sum)

variable {Lf σ : ℝ} {t : ℕ → ℝ}

/-- A sequence equals the predefined diminishing mirror-descent schedule exactly when every
term is `√(2σ) / (L_f √(k + 1))`. -/
theorem predefined_eq_iff :
    t = mirror_descent_predefined_diminishing_stepsize Lf σ ↔
      ∀ k, t k = Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  constructor
  · intro h k
    rw [h, mirror_descent_predefined_diminishing_stepsize_apply]
  · intro h
    funext k
    rw [h k, mirror_descent_predefined_diminishing_stepsize_apply]

/-- For positive `Lf`, the predefined diminishing mirror-descent schedule is nonincreasing. -/
lemma antitone_predefined
    (hLf : 0 < Lf) :
    Antitone (mirror_descent_predefined_diminishing_stepsize Lf σ) := by
  -- Increasing the index increases the square-root denominator, so the closed-form stepsizes
  -- decrease monotonically.
  intro i j hij
  rw [mirror_descent_predefined_diminishing_stepsize_apply,
    mirror_descent_predefined_diminishing_stepsize_apply]
  have hnum_nonneg : 0 ≤ Real.sqrt (2 * σ) := by positivity
  have hden_pos : 0 < Lf * Real.sqrt ((i : ℝ) + 1) := by positivity
  have hden_le :
      Lf * Real.sqrt ((i : ℝ) + 1) ≤
        Lf * Real.sqrt ((j : ℝ) + 1) := by
    have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hij
    have hsqrt_le : Real.sqrt ((i : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + 1) :=
      Real.sqrt_le_sqrt hij_real
    nlinarith [hLf, hsqrt_le]
  exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le

/-- The sum of the predefined diminishing steps through iteration `k` equals the
inverse-square-root prefix sum scaled by `√(2σ) / L_f`. -/
lemma sum_predefined
    (h_stepsize : t = mirror_descent_predefined_diminishing_stepsize Lf σ)
    (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) =
      (Real.sqrt (2 * σ) / Lf) * inverseSqrtPrefixSum k := by
  -- Pull the constant factor `√(2σ) / L_f` out of the explicit stepsize formula.
  rw [h_stepsize, inverseSqrtPrefixSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [mirror_descent_predefined_diminishing_stepsize_apply]
  ring_nf

end MirrorDescent

end

section

variable {E : Type u} [NormedAddCommGroup E]

/-- The adaptive mirror-descent stepsize family uses the fallback bound `L_f` when
`‖g k‖ = 0` and otherwise uses the realized norm `‖g k‖`. -/
def mirror_descent_adaptive_stepsize (Lf σ : ℝ) (g : ℕ → E) : ℕ → ℝ :=
  fun k ↦
    if _ : ‖g k‖ = 0 then
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))
    else
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1))

/-- If the chosen subgradient vanishes at iteration `k`, the adaptive stepsize rule agrees with the
fallback formula `√(2σ) / (L_f √(k + 1))`. -/
@[simp] theorem mirror_descent_adaptive_stepsize_apply_zero
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k = 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  simp [mirror_descent_adaptive_stepsize, hg]

/-- If the chosen subgradient is nonzero at iteration `k`, the adaptive stepsize rule is
`√(2σ) / (‖g_k‖ √(k + 1))`. -/
@[simp] theorem mirror_descent_adaptive_stepsize_apply_nonzero
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k ≠ 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1)) := by
  have hnorm : ‖g k‖ ≠ 0 := by
    intro hzero
    exact hg (by simpa [norm_eq_zero] using hzero)
  simp [mirror_descent_adaptive_stepsize, hnorm]

end

section

/-- The constant mirror-descent step family on the first `N + 1` iterations has value
`√(2 * Theta0 * σ) / (Lf * √(N + 1))`. -/
def mirror_descent_textbook_stepsize (Theta0 Lf σ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun _ ↦ Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N + 1 : ℝ))

/-- Evaluating the textbook step family at any iteration index returns the same constant value. -/
@[simp] theorem mirror_descent_textbook_stepsize_apply
    (Theta0 Lf σ : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    mirror_descent_textbook_stepsize Theta0 Lf σ N i =
      Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N + 1 : ℝ)) := rfl

/-- For positive `Lf` and `σ`, specializing the fixed-iteration uniform minimizer to the
mirror-descent coefficients gives the textbook constant stepsize
`√(2 * Theta0 * σ) / (Lf * √(N + 1))`. -/
theorem fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize
    (Theta0 Lf σ : ℝ) (N : ℕ)
    (hLf : 0 < Lf) (hσ : 0 < σ) :
    fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ)) =
      mirror_descent_textbook_stepsize Theta0 Lf σ N := by
  ext i
  by_cases hTheta0 : 0 ≤ Theta0
  · have hNpos : 0 < (N + 1 : ℝ) := by positivity
    have hDenSqrt :
        Real.sqrt (Lf ^ 2 * (N + 1 : ℝ)) = Real.sqrt (Lf ^ 2) * Real.sqrt (N + 1 : ℝ) := by
      rw [Real.sqrt_mul (by positivity)]
    -- For nonnegative `Theta0`, rewrite the canonical minimizer into the textbook square-root form.
    calc
      fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ)) i
          = Real.sqrt (Theta0 / ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ))) := by
              simp [fixed_iteration_uniform_steps_apply, Fintype.card_fin]
      _ = Real.sqrt ((2 * Theta0 * σ) / (Lf ^ 2 * (N + 1 : ℝ))) := by
            congr 1
            field_simp [hLf.ne', hσ.ne', hNpos.ne']
      _ = Real.sqrt (2 * Theta0 * σ) / Real.sqrt (Lf ^ 2 * (N + 1 : ℝ)) := by
            rw [Real.sqrt_div (by positivity)]
      _ = Real.sqrt (2 * Theta0 * σ) / (Real.sqrt (Lf ^ 2) * Real.sqrt (N + 1 : ℝ)) := by
            rw [hDenSqrt]
      _ = Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N + 1 : ℝ)) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_pos hLf]
      _ = mirror_descent_textbook_stepsize Theta0 Lf σ N i := by
            simp [mirror_descent_textbook_stepsize_apply]
  · have hTheta0_nonpos : Theta0 ≤ 0 := le_of_not_ge hTheta0
    have hDenPos : 0 < ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ)) := by
      positivity
    have hLeftArgNonpos :
        Theta0 / ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ)) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg hTheta0_nonpos hDenPos.le
    have hRightArgNonpos : 2 * Theta0 * σ ≤ 0 := by
      nlinarith
    -- For negative `Theta0`, both square-root arguments are nonpositive, so both sides vanish.
    simp [
      fixed_iteration_uniform_steps_apply,
      Fintype.card_fin,
      mirror_descent_textbook_stepsize_apply,
      Real.sqrt_eq_zero_of_nonpos hLeftArgNonpos,
      Real.sqrt_eq_zero_of_nonpos hRightArgNonpos
    ]

/-- For positive `Lf` and `σ`, the uniform fixed-iteration schedule with coefficient
`Lf ^ 2 / (2 * σ)` equals the constant `√(2 * Theta0 * σ) / (Lf * √N)` on `Fin N`. -/
theorem fixed_iteration_uniform_steps_eq_mirror_c_textbook_stepsize
    (Theta0 Lf σ : ℝ) (N : ℕ) (hLf : 0 < Lf) (hσ : 0 < σ) :
    fixed_iteration_uniform_steps (Fin N) Theta0 (Lf ^ 2 / (2 * σ)) =
      fun _ : Fin N ↦ Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N : ℝ)) := by
  cases N with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ N =>
      rw [fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize Theta0 Lf σ N hLf hσ]
      funext i
      rw [mirror_descent_textbook_stepsize_apply, Nat.cast_succ]

section

variable {t : ℕ → ℝ} {Lf σ : ℝ}

/-- If the first `N` steps have the constant mirror-descent value
`√(2 * Theta0 * σ) / (Lf * √N)` with positive `Lf` and `σ`, their restriction to `Fin N`
is the uniform fixed-iteration schedule with coefficient `Lf ^ 2 / (2 * σ)`. -/
lemma mirrorCRestrictedSteps_eq_fixedIterationUniformSteps
    (Theta0 : ℝ) {N : ℕ}
    (h_stepsize :
      ∀ n : Fin N, t n = Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N : ℝ)))
    (hLf : 0 < Lf) (hσ : 0 < σ) :
    (fun n : Fin N ↦ t n) =
      fixed_iteration_uniform_steps (Fin N) Theta0 (Lf ^ 2 / (2 * σ)) := by
  funext n
  rw [h_stepsize n]
  rw [fixed_iteration_uniform_steps_eq_mirror_c_textbook_stepsize Theta0 Lf σ N hLf hσ]

end

/-- For positive `Lf` and `σ`, if the first `N + 1` steps follow the uniform schedule
with coefficient `Lf ^ 2 / (2 * σ)` and the first step is positive, then `Theta0` is positive. -/
lemma theta0_pos_of_prefix_eq_fixedIterationUniformSteps
    {Theta0 Lf σ : ℝ} {N : ℕ} {t : ℕ → ℝ}
    (hLf : 0 < Lf) (hσ : 0 < σ) (ht0 : 0 < t 0)
    (h_stepsize :
      (fun n : Fin (N + 1) ↦ t n) =
        fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ))) :
    0 < Theta0 := by
  -- Read the prefix equality at the first iteration to identify `t 0` with the uniform constant.
  have h_zero :
      t 0 =
        Real.sqrt (Theta0 / ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ))) := by
    simpa [fixed_iteration_uniform_steps_apply, Fintype.card_fin] using
      congrArg (fun s : Fin (N + 1) → ℝ => s 0) h_stepsize
  have hsqrt_pos :
      0 <
        Real.sqrt (Theta0 / ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ))) := by
    rw [← h_zero]
    exact ht0
  have hden_pos : 0 < (Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ) := by
    positivity
  have harg_pos :
      0 < Theta0 / ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ)) := by
    exact Real.sqrt_pos.1 hsqrt_pos
  -- A positive quotient with positive denominator forces `Theta0` itself to be positive.
  by_contra hTheta0_nonpos
  have hsqrt_eq_zero :
      Real.sqrt (Theta0 / ((Lf ^ 2 / (2 * σ)) * (N + 1 : ℝ))) = 0 := by
    apply Real.sqrt_eq_zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hTheta0_nonpos) hden_pos.le
  rw [hsqrt_eq_zero] at hsqrt_pos
  exact lt_irrefl 0 hsqrt_pos

/-- The optimal constant mirror-descent stepsize is positive at every iteration index when
`Theta0`, `Lf`, and `σ` are positive. -/
theorem mirror_descent_optimal_constant_stepsize_pos
    (Theta0 Lf σ : ℝ) (N : ℕ) (hTheta0 : 0 < Theta0) (hLf : 0 < Lf) (hσ : 0 < σ) :
    ∀ i : Fin (N + 1),
      0 < mirror_descent_textbook_stepsize Theta0 Lf σ N i := by
  have hβ : 0 < Lf ^ 2 / (2 * σ) := by
    positivity
  -- Transport positivity from the canonical fixed-iteration uniform minimizer.
  intro i
  have hcanonical :
      0 < fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ)) i :=
    fixed_iteration_uniform_steps_pos (ι := Fin (N + 1)) (α := Theta0)
      (β := Lf ^ 2 / (2 * σ)) hTheta0 hβ i
  have hstep :
      fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ)) i =
        mirror_descent_textbook_stepsize Theta0 Lf σ N i := by
    simpa using congrArg (fun t : Fin (N + 1) → ℝ => t i)
      (fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize
        Theta0 Lf σ N hLf hσ)
  rw [hstep] at hcanonical
  simpa using hcanonical

/-- For positive `Theta0`, `Lf`, and `σ`, the uniform objective value
`2 * √(Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1))` equals the mirror-descent bound
`Lf * √(2 * Theta0) / √(σ * (N + 1))`. -/
lemma mirrorDescentUniformObjectiveValueEqTextbookBound
    (Theta0 Lf σ : ℝ) (N : ℕ) (hTheta0 : 0 < Theta0) (hLf : 0 < Lf) (hσ : 0 < σ) :
    2 * Real.sqrt (Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1 : ℝ)) =
      Lf * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
  have hLfSqrt : Lf = Real.sqrt (Lf ^ 2) := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hLf]
  have hSqrtFour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    norm_num
  symm
  -- Rewrite the textbook expression into one square root and then simplify the inside scalar.
  calc
    Lf * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ))
        = Real.sqrt (Lf ^ 2) * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
            rw [← hLfSqrt]
    _ = Real.sqrt (Lf ^ 2) * (Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ))) := by
          rw [← mul_div_assoc]
    _ = Real.sqrt (Lf ^ 2) * Real.sqrt ((2 * Theta0) / (σ * (N + 1 : ℝ))) := by
          rw [← Real.sqrt_div (by positivity)]
    _ = Real.sqrt ((Lf ^ 2) * ((2 * Theta0) / (σ * (N + 1 : ℝ)))) := by
          rw [← Real.sqrt_mul (by positivity)]
    _ = Real.sqrt (4 * (Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1 : ℝ))) := by
          congr 1
          field_simp [hσ.ne']
          ring
    _ = Real.sqrt 4 * Real.sqrt (Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1 : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
    _ = 2 * Real.sqrt (Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1 : ℝ)) := by
          rw [hSqrtFour]

/-- For positive `Theta0`, `Lf`, and `σ`, with `α = Theta0`,
`β = Lf ^ 2 / (2 * σ)`, and `m = N + 1`, the mirror-descent
fixed-iteration bound is minimized by the constant stepsize
`√(2 * Theta0 * σ) / (Lf * √(N + 1))`, and the attained value is
`Lf * √(2 * Theta0) / √(σ * (N + 1))`, which is the explicit `O(1 / √N)` bound. -/
theorem mirror_descent_optimal_constant_stepsize_minimizes_fixed_iteration_bound
    (Theta0 Lf σ : ℝ) (N : ℕ) (hTheta0 : 0 < Theta0) (hLf : 0 < Lf) (hσ : 0 < σ) :
    IsMinOn (fixed_iteration_objective Theta0 (Lf ^ 2 / (2 * σ)))
        {t : Fin (N + 1) → ℝ | ∀ i, 0 < t i}
        (mirror_descent_textbook_stepsize Theta0 Lf σ N) ∧
      fixed_iteration_objective Theta0 (Lf ^ 2 / (2 * σ))
          (mirror_descent_textbook_stepsize Theta0 Lf σ N) =
        Lf * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
  have hβ : 0 < Lf ^ 2 / (2 * σ) := by
    positivity
  constructor
  · -- Transport the fixed-iteration minimizer statement through the equality of stepsizes.
    simpa [fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize
      Theta0 Lf σ N hLf hσ] using
      fixed_iteration_objective_minimized_by_uniform_steps (ι := Fin (N + 1))
        (α := Theta0) (β := Lf ^ 2 / (2 * σ)) hTheta0 hβ
  · -- Evaluate the canonical minimizer, rewrite the schedule, and normalize the closed form.
    calc
      fixed_iteration_objective Theta0 (Lf ^ 2 / (2 * σ))
          (mirror_descent_textbook_stepsize Theta0 Lf σ N)
          =
            fixed_iteration_objective Theta0 (Lf ^ 2 / (2 * σ))
              (fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ))) := by
                rw [fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize
                  Theta0 Lf σ N hLf hσ]
      _ = 2 * Real.sqrt (Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1 : ℝ)) := by
            simpa using
              fixed_iteration_objective_uniform_step_value (ι := Fin (N + 1))
                (α := Theta0) (β := Lf ^ 2 / (2 * σ)) hTheta0 hβ
      _ = Lf * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
            exact mirrorDescentUniformObjectiveValueEqTextbookBound
              Theta0 Lf σ N hTheta0 hLf hσ

end

end
