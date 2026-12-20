/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Matrix.Normed
public import ReasLib.Data.Real.Positive

/-!
# Variational denoising objectives

For data `d) in a real normed space, the fidelity term is
`‖x - d‖² / 2`. The objective adds an extended-real regularizer to this
term, and its optimal value is the infimum of the objective over all
signals. The two-dimensional specialization uses total variation as the
regularizer for a rectangular array.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

universe u v

noncomputable section

section

variable {E : Type u}
variable [NormedAddCommGroup E]

/-- The quadratic denoising data-fidelity term is half the squared norm of the difference
from the datum, viewed as an extended real number. -/
def denoising_data_fidelity (d : E) : E → EReal :=
  fun x ↦ ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)

/-- Evaluating the denoising data-fidelity term gives half the squared norm of `x - d`. -/
@[simp] theorem denoising_data_fidelity_apply (d x : E) :
    denoising_data_fidelity d x = ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) := rfl

end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E]

/-- The denoising objective is the sum of the quadratic data-fidelity term and the
regularizer composed with the map `A`. -/
abbrev denoising_problem_objective
    (d : E) (R : Y → EReal) (A : E → Y) : E → EReal :=
  denoising_data_fidelity d + R ∘ A

/-- Evaluating the denoising objective adds the regularizer at `A x` to half the squared
norm of `x - d`. -/
@[simp] theorem denoising_problem_objective_apply
    (d : E) (R : Y → EReal) (A : E → Y) (x : E) :
    denoising_problem_objective d R A x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + R (A x) := rfl


section

variable {m n : ℕ}

/-- The two-dimensional total-variation denoising objective specializes the generic
denoising objective to matrices, the identity forward map, and a positive
real scaling of an arbitrary matrix regularizer. -/
abbrev two_dimensional_total_variation_denoising_objective
    (TV : Matrix (Fin m) (Fin n) ℝ → ℝ) (d : Matrix (Fin m) (Fin n) ℝ) (lam : PosReal) : Matrix (Fin m) (Fin n) ℝ → EReal :=
  denoising_problem_objective d
    (fun x ↦ ↑((lam : ℝ) * TV x))
    id

/-- Evaluating the two-dimensional total-variation denoising objective gives
half the squared Frobenius norm of the residual plus the scaled regularizer. -/
@[simp] theorem two_dimensional_total_variation_denoising_objective_apply
    (TV : Matrix (Fin m) (Fin n) ℝ → ℝ) (d x : Matrix (Fin m) (Fin n) ℝ) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective TV d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + ↑((lam : ℝ) * TV x) := rfl

end

/-- The denoising optimal value is the infimum of the range of its objective. -/
abbrev denoising_problem_optimal_value
    (d : E) (R : Y → EReal) (A : E → Y) : EReal :=
  sInf (Set.range (denoising_problem_objective d R A))

/-- Expanding the denoising optimal value gives the infimum of the attained objective
values. -/
theorem denoising_problem_optimal_value_eq_sInf
    (d : E) (R : Y → EReal) (A : E → Y) :
    denoising_problem_optimal_value d R A =
      sInf (Set.range (denoising_problem_objective d R A)) := rfl

end
