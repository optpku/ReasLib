import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Algorithm_11_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6776e1072960979a199d9b36





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

open Metric

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 11.1 lives in the stochastic projected-subgradient domain.

Domain sampling identifies the owner abstraction as:
- `stochastic_projected_subgradient_method` from Algorithm 8.10, the `core/canonical` pathwise
  stochastic projected-subgradient recursion;
- `stochastic_projected_subgradient_method_succ`, the canonical one-step unfolding theorem for that
  recursion;
- `projected_subgradient_method` from Algorithm 8.3, the deterministic companion owner;
- `metricProjection` / `projectionPoint` from Proposition 3.12, the projection owner layer.

The primitive data here are only the feasible set `C`, the current feasible point `x^k`, the
positive stepsize `t_k`, the realized sampled index `i_k`, and the component subgradient family
`f'_i`. The Chapter 11 formula is therefore a `bridge/view`: it is the one-step specialization of
the existing Chapter 8 owner to a constant stepsize and realized sampled index, not a second
projected-update owner. -/

/- Algorithm 11.1: the underlying pathwise stochastic projected-subgradient recursion is the
existing Chapter 8 owner `stochastic_projected_subgradient_method`. -/
recall stochastic_projected_subgradient_method
recall stochastic_projected_subgradient_method_succ

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
variable (hC_convex : Convex ℝ C) (subgrad : ι → C → E) (t : PosReal) (xk : C) (ik : ι)

local notation "x⁺" =>
  stochastic_projected_subgradient_method C hC_nonempty hC_closed hC_convex
    (fun _ x j ↦ subgrad j x) (fun _ ↦ (t : ℝ)) xk 1 ik

/-  Specializing the Chapter 8 stochastic projected-subgradient owner to one step, constant
stepsize `t_k`, and realized sample `i_k` yields the Chapter 11 update
`P_C (x^k - t_k f'_{i_k}(x^k))`. -/

theorem recovered_0 :
    x⁺ =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((xk : E) - (t : ℝ) • subgrad ik xk) := by
  first
  | exact _root_.stochastic_projected_subgradient_method_one_step_eq
  | solve | apply _root_.stochastic_projected_subgradient_method_one_step_eq <;> assumption

#print axioms recovered_0

@[simp] theorem recovered_1 :
    (x⁺ : E) =
      Pp[C, hC_nonempty, hC_closed, hC_convex]
        ((xk : E) - (t : ℝ) • subgrad ik xk) := by
  first
  | exact _root_.stochastic_projected_subgradient_method_one_step_coe_eq
  | solve | apply _root_.stochastic_projected_subgradient_method_one_step_coe_eq <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 :
    (x⁺ : E) ∈ C := by
  first
  | exact _root_.stochastic_projected_subgradient_method_one_step_mem
  | solve | apply _root_.stochastic_projected_subgradient_method_one_step_mem <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_6776e1072960979a199d9b36
