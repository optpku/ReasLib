import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_744185e5931c07db2ad6aafd




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

noncomputable section

section

variable {E : Type u}
variable [NormedAddCommGroup E]

/- Definition 12.10 is `source-facing`: it introduces the denoising objective consisting of a
quadratic data-fidelity term together with a regularizer applied after the linear map `A`.

Domain sampling in the chapter/project gives the relevant owner split:
- `composite_model_objective` from Definition 10.2 is the canonical owner for two-term objectives;
- `dual_based_proximal_gradient_primal_optimal_value` from Definition 12.1 is already the chapter
  owner for the associated whole-space optimal value `sInf (Set.range ...)`;
- Definition 12.14 reuses `composite_model_objective` together with `finite_sum_objective` for the
  analogous block finite-sum primal objective, rather than rebuilding a separate Chapter 12 owner.

Primitive data here are only the datum `d`, the regularizer `R`, and the linear map `A`. The
quadratic fidelity term and denoising objective are source-facing data; the optimal-value API is
derived and should remain a thin denoising-level bridge to the existing Chapter 12.1 owner rather
than a parallel reconstruction of the same `sInf (Set.range ...)` definition. -/

/-  The quadratic data-fidelity term `x ↦ (1 / 2) ‖x - d‖^2` in the denoising problem. -/

def recovered_0 (d : E) : E → EReal :=
  fun x ↦ ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)

-- Proof sketch: unfold `denoising_data_fidelity`; the value at `x` is exactly the half squared
-- norm distance from `x` to the datum `d`.
/-  Evaluating the denoising data-fidelity term gives `(1 / 2) ‖x - d‖^2`. -/

example : @recovered_0 = @_root_.denoising_data_fidelity := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (d x : E) :
    denoising_data_fidelity d x = ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) := by
  first
  | exact _root_.denoising_data_fidelity_apply
  | exact _root_.denoising_data_fidelity_apply (d := d) (x := x)
  | solve | apply _root_.denoising_data_fidelity_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E]

/- Semantic search note: `lean_leansearch` was unavailable in this environment, so the repair
follows the nearby Chapter 12 precedent of using a labeled recall for the canonical composite
objective owner and a thin source-facing bridge abbreviation. -/
/- Definition 12.10: the denoising problem objective is
`x ↦ (1 / 2) ‖x - d‖^2 + R (A x)`, realized as the Chapter 10 composite objective with quadratic
data-fidelity term and regularizer `R` composed with the map `A`. -/
recall composite_model_objective
recall composite_model_objective_apply
recall dual_based_proximal_gradient_primal_optimal_value_eq_sInf

/-  The Chapter 12 source-facing denoising objective, realized as the composite objective with
quadratic data-fidelity term and regularizer `R` composed with the map `A`. -/

abbrev recovered_2
    (d : E) (R : Y → EReal) (A : E → Y) : E → EReal :=
  composite_model_objective (denoising_data_fidelity d) (R ∘ A)

-- Proof sketch: unfold `denoising_problem_objective` through `composite_model_objective` and then
-- evaluate the quadratic data-fidelity term at `x`.
/-  Evaluating the denoising problem objective at `x` gives `(1 / 2) ‖x - d‖^2 + R (A x)`. -/

example : @recovered_2 = @_root_.denoising_problem_objective := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (d : E) (R : Y → EReal) (A : E → Y) (x : E) :
    denoising_problem_objective d R A x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + R (A x) := by
  first
  | exact _root_.denoising_problem_objective_apply
  | exact _root_.denoising_problem_objective_apply (d := d) (R := R) (A := A) (x := x)
  | solve | apply _root_.denoising_problem_objective_apply <;> assumption

#print axioms recovered_3

abbrev recovered_4
    (d : E) (R : Y → EReal) (A : E → Y) : EReal :=
  dual_based_proximal_gradient_primal_optimal_value (denoising_data_fidelity d) R A

-- Proof sketch: unfold `denoising_problem_optimal_value`; by Definition 12.1 it is the infimum
-- of the attained values of `denoising_problem_objective d R A`.
/-  Expanding the denoising optimal value gives the infimum of the attained denoising objective
values. -/

example : @recovered_4 = @_root_.denoising_problem_optimal_value := rfl
#print axioms recovered_4

theorem recovered_5
    (d : E) (R : Y → EReal) (A : E → Y) :
    denoising_problem_optimal_value d R A =
      sInf (Set.range (denoising_problem_objective d R A)) := by
  first
  | exact _root_.denoising_problem_optimal_value_eq_sInf
  | exact _root_.denoising_problem_optimal_value_eq_sInf (d := d) (R := R) (A := A)
  | solve | apply _root_.denoising_problem_optimal_value_eq_sInf <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_744185e5931c07db2ad6aafd
