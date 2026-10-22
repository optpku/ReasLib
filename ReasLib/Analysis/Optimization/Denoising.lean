module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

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
