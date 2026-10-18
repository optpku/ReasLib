import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_61
import ReasLib.Analysis.Optimization.NonEuclideanGradientMethod
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_60622ce2d8011f6b033129ff





local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u


open scoped DualNorm

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Algorithm 10.61 is `source-facing` in the chapter's non-Euclidean first-order API.

Domain sampling identifies the canonical owner declarations already present in the workspace:
- `fderiv` for the Fréchet derivative `f'(x^k)` in the ambient normed space;
- the operator norm on `E →L[ℝ] ℝ`, written on this theorem surface as `‖·‖_*`;
- `Λ[·]` from Lemma 10.61 for the source set `Λ_{f'(x^k)}`;
- `PosReal` from Chapter 6 for the positive curvature parameters `L_k > 0`.

Because the source algorithm makes a noncanonical choice
`f'(x^k)^† ∈ Λ_{f'(x^k)}` at each step, the clean public interface is a concrete recursion driven
by an explicit counterpart-selection rule, together with an admissibility predicate recording that
the chosen vectors are indeed primal counterparts along the generated trajectory. -/

/-  Algorithm 10.61: given an initial point `x^0 = x0`, a positive curvature sequence `L_k`, and
a rule `counterpart` selecting a primal counterpart of the current derivative, the non-Euclidean
gradient method generates iterates by
`x^(k+1) = x^k - (‖f'(x^k)‖_* / L_k) f'(x^k)^†`. -/

def recovered_0
    (f : E → ℝ) (counterpart : ℕ → E → E) (L : ℕ → PosReal) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := non_euclidean_gradient_method f counterpart L x0 k
      xk - (‖fderiv ℝ f xk‖_* / (L k : ℝ)) • counterpart k xk

/-  The chosen primal-counterpart sequence along the non-Euclidean gradient trajectory generated
by `counterpart`, `L`, and `x0`. -/

example : @recovered_0 = @_root_.non_euclidean_gradient_method := by
  funext E instNorm instSpace f counterpart L x0 k
  cases k <;> rfl
#print axioms recovered_0

def recovered_1
    (f : E → ℝ) (counterpart : ℕ → E → E) (L : ℕ → PosReal) (x0 : E) : ℕ → E :=
  fun k ↦ counterpart k (non_euclidean_gradient_method f counterpart L x0 k)

/-  A counterpart-selection rule is admissible for the non-Euclidean gradient method when, along
the generated trajectory, each selected vector belongs to the primal-counterpart set
`Λ_{f'(x^k)}` of the current Fréchet derivative. -/

example : @recovered_1 = @_root_.non_euclidean_gradient_method_counterpart_sequence := rfl
#print axioms recovered_1

def recovered_2
    (f : E → ℝ) (counterpart : ℕ → E → E) (L : ℕ → PosReal) (x0 : E) : Prop :=
  ∀ k : ℕ,
    let xk := non_euclidean_gradient_method f counterpart L x0 k
    DifferentiableAt ℝ f xk ∧
      counterpart k xk ∈ Λ[fderiv ℝ f xk]


example : @recovered_2 = @_root_.non_euclidean_gradient_method_is_admissible := rfl
#print axioms recovered_2
section Theorems

variable {f : E → ℝ} {counterpart : ℕ → E → E} {L : ℕ → PosReal} {x0 : E}

local notation "x" => non_euclidean_gradient_method f counterpart L x0
local notation "xDagger" => non_euclidean_gradient_method_counterpart_sequence f counterpart L x0

-- Proof sketch: unfold the recursive definition of `non_euclidean_gradient_method` at the base
-- index `0`.
/-  The non-Euclidean gradient method starts at the prescribed initial point `x^0 = x0`. -/

@[simp] theorem recovered_3
    :
    x 0 = x0 := by
  first
  | exact _root_.non_euclidean_gradient_method_zero
  | solve | apply _root_.non_euclidean_gradient_method_zero <;> assumption

#print axioms recovered_3

theorem recovered_4
    (k : ℕ) :
    x (k + 1) = x k - (‖fderiv ℝ f (x k)‖_* / (L k : ℝ)) • counterpart k (x k) := by
  first
  | exact _root_.non_euclidean_gradient_method_succ
  | exact _root_.non_euclidean_gradient_method_succ (k := k)
  | solve | apply _root_.non_euclidean_gradient_method_succ <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (k : ℕ) :
    xDagger k = counterpart k (x k) := by
  first
  | exact _root_.non_euclidean_gradient_method_counterpart_sequence_apply
  | exact _root_.non_euclidean_gradient_method_counterpart_sequence_apply (k := k)
  | solve | apply _root_.non_euclidean_gradient_method_counterpart_sequence_apply <;> assumption

#print axioms recovered_5

theorem recovered_6
    (h : non_euclidean_gradient_method_is_admissible f counterpart L x0) (k : ℕ) :
    DifferentiableAt ℝ f (x k) := by
  first
  | exact _root_.non_euclidean_gradient_method_differentiableAt
  | exact _root_.non_euclidean_gradient_method_differentiableAt (h := h) (k := k)
  | solve | apply _root_.non_euclidean_gradient_method_differentiableAt <;> assumption

#print axioms recovered_6

theorem recovered_7
    (h : non_euclidean_gradient_method_is_admissible f counterpart L x0) (k : ℕ) :
    counterpart k (x k) ∈ Λ[fderiv ℝ f (x k)] := by
  first
  | exact _root_.non_euclidean_gradient_method_counterpart_mem
  | exact _root_.non_euclidean_gradient_method_counterpart_mem (h := h) (k := k)
  | solve | apply _root_.non_euclidean_gradient_method_counterpart_mem <;> assumption

#print axioms recovered_7

theorem recovered_8
    (h : non_euclidean_gradient_method_is_admissible f counterpart L x0) (k : ℕ) :
    xDagger k ∈ Λ[fderiv ℝ f (x k)] := by
  first
  | exact _root_.NonEuclideanGradientMethod.counterpartSequence_mem
  | exact _root_.NonEuclideanGradientMethod.counterpartSequence_mem (h := h) (k := k)
  | solve | apply _root_.NonEuclideanGradientMethod.counterpartSequence_mem <;> assumption

#print axioms recovered_8
end Theorems

end


end


end Recovery_F_60622ce2d8011f6b033129ff
