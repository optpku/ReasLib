/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.EReal.Operations
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Filter.Extr

/-!
# Stepsize rules for conditional gradient

The predefined rule uses `2 / (k + 2)` at iteration `k`. The adaptive rule
divides the current gap by the smoothness constant times the squared direction
norm and caps the result at one. It uses a full step when that denominator
vanishes and belongs to `[0, 1]` whenever the gap is nonnegative.

Exact line-search stepsizes minimize the composite objective along the segment
from the current iterate to the search point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

universe u

noncomputable section

section

/-- The predefined diminishing stepsize strategy uses the scalar `t_k = 2 / (k + 2)` at iteration `k`. -/
def conditional_gradient_predefined_diminishing_stepsize (k : ℕ) : ℝ :=
  2 / (k + 2 : ℝ)

/-- Evaluating the predefined conditional-gradient stepsize gives the formula `2 / (k + 2)`. -/
@[simp] theorem conditional_gradient_predefined_diminishing_stepsize_eq (k : ℕ) :
    conditional_gradient_predefined_diminishing_stepsize k = 2 / (k + 2 : ℝ) :=
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E]

/-- The adaptive stepsize strategy at the current iterate `x` and search point `p` uses the current gap value `Sx` through the scalar
`min {1, Sx / (L_f ‖p - x‖²)}` on the nondegenerate branch `L_f ≠ 0` and `p ≠ x`, while the
degenerate cases `L_f = 0` or `‖p - x‖ = 0` are recorded explicitly by the fallback value `1`. -/
def conditional_gradient_adaptive_stepsize
    (Sx : ℝ) (Lf : NNReal) (x p : E) : ℝ :=
  if ‖p - x‖ = 0 ∨ Lf = 0 then 1
  else min (1 : ℝ) (Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)))

/-- Expanding the adaptive conditional-gradient stepsize exposes its guarded formula. -/
@[simp] theorem conditional_gradient_adaptive_stepsize_eq
    (Sx : ℝ) (Lf : NNReal) (x p : E) :
    conditional_gradient_adaptive_stepsize Sx Lf x p =
      if ‖p - x‖ = 0 ∨ Lf = 0 then 1
      else min (1 : ℝ) (Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) :=
  rfl

/-- If the search point agrees with the current iterate, the adaptive conditional-gradient
stepsize takes its explicit fallback value `1`. -/
@[simp] theorem conditional_gradient_adaptive_stepsize_eq_one_of_eq
    (Sx : ℝ) (Lf : NNReal) (x : E) :
    conditional_gradient_adaptive_stepsize Sx Lf x x = 1 := by
  simp [conditional_gradient_adaptive_stepsize]

/-- If `L_f = 0`, the adaptive conditional-gradient stepsize takes its explicit fallback
value `1`. -/
@[simp] theorem conditional_gradient_adaptive_stepsize_eq_one_of_Lf_eq_zero
    (Sx : ℝ) (x p : E) {Lf : NNReal} (hLf : Lf = 0) :
    conditional_gradient_adaptive_stepsize Sx Lf x p = 1 := by
  simp [conditional_gradient_adaptive_stepsize, hLf]

/-- On the nondegenerate branch `L_f ≠ 0` and `p ≠ x`, the adaptive conditional-gradient
stepsize is the minimum `min {1, Sx / (L_f ‖p - x‖²)}`. -/
theorem conditional_gradient_adaptive_stepsize_of_ne
    (Sx : ℝ) {Lf : NNReal} {x p : E} (hp : p ≠ x) (hLf : Lf ≠ 0) :
    conditional_gradient_adaptive_stepsize Sx Lf x p =
      min (1 : ℝ) (Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) := by
  have hnorm : ‖p - x‖ ≠ 0 := by
    intro hnorm
    apply hp
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  simp [conditional_gradient_adaptive_stepsize, hnorm, hLf]

/-- The adaptive conditional-gradient stepsize lies in the unit interval whenever the gap is
nonnegative. -/
theorem conditional_gradient_adaptive_stepsize_mem_Icc
    {E : Type u} [NormedAddCommGroup E]
    {Sx : ℝ} (hSx : 0 ≤ Sx) (Lf : NNReal) (x p : E) :
    conditional_gradient_adaptive_stepsize Sx Lf x p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hdeg : ‖p - x‖ = 0 ∨ Lf = 0
  · simpa [Set.mem_Icc, conditional_gradient_adaptive_stepsize, ite_eq_left hdeg] using
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  · have hLf_nonneg : 0 ≤ (Lf : ℝ) := by exact_mod_cast Lf.2
    have hdiv_nonneg :
        0 ≤ Sx / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)) := by
      exact div_nonneg hSx (mul_nonneg hLf_nonneg (sq_nonneg ‖p - x‖))
    rw [Set.mem_Icc, conditional_gradient_adaptive_stepsize, ite_eq_right hdeg]
    constructor
    · exact le_min zero_le_one hdiv_nonneg
    · exact min_le_left _ _

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The exact line search stepsizes at the current iterate `x` and search point `p` are the scalars `t ∈ [0, 1]` that minimize the one-dimensional restriction
`u ↦ F (x + u (p - x))`. -/
def conditional_gradient_exact_line_search_stepsizes
    (F : E → EReal) (x p : E) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩
    {t | IsMinOn (fun u ↦ F (x + u • (p - x))) (Set.Icc (0 : ℝ) 1) t}

/-- A scalar belongs to the exact line search set exactly when it lies in
`[0, 1]` and minimizes `u ↦ F (x + u (p - x))` on that interval. -/
@[simp] theorem mem_conditional_gradient_exact_line_search_stepsizes_iff
    {F : E → EReal} {x p : E} {t : ℝ} :
    t ∈ conditional_gradient_exact_line_search_stepsizes F x p ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMinOn (fun u ↦ F (x + u • (p - x))) (Set.Icc (0 : ℝ) 1) t :=
  by
    simp [conditional_gradient_exact_line_search_stepsizes]

end

