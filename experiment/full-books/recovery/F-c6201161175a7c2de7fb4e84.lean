import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c6201161175a7c2de7fb4e84






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 13.1 is `source-facing`: the textbook specifies a feasible iterate `x^k`, a chosen
linear-minimization point `p^k ∈ argmin_{p ∈ C} ⟪p, ∇ f(x^k)⟫`, and a chosen stepsize
`t_k ∈ [0, 1]`.

Domain sampling against the nearby Chapter 13 owners identifies:
- `generalized_conditional_gradient_argmin` from Definition 13.4 as the canonical argmin owner
  for the linearized subproblem;
- `extendedIndicator` from Chapter 2 as the canonical way to encode the feasibility set `C`
  inside that owner;
- the Chapter 10 and 13 algorithm pattern that non-single-valued updates are recorded by a
  trajectory predicate on explicit sequences rather than by a deterministic recursive map.

Accordingly, this file is a `bridge/view` specialization of the generalized conditional-gradient
argmin owner to the constrained case `g = extendedIndicator C`. The public API keeps the source
trajectory predicate and derives the textbook feasible-minimizer reading from the canonical owner,
rather than duplicating a second constrained-only argmin definition. -/

variable (f : E → EReal) (C : Set E) (x p : ℕ → E) (t : ℕ → Set.Icc (0 : ℝ) 1)

/- Algorithm 13.1 is the constrained specialization of the canonical Chapter 13 generalized
trajectory owner, obtained by taking `g = extendedIndicator C`. -/
#check is_generalized_conditional_gradient_trajectory
  (fun y ↦ (f y).toReal) (extendedIndicator C) x p t

variable {f C x p t}

-- Proof sketch: unfold `generalized_conditional_gradient_argmin` and
-- `generalized_conditional_gradient_subproblem`,
-- then expand `extendedIndicator C`. Outside `C` the value is `⊤`, so minimizers must lie in `C`;
-- on `C` the indicator term vanishes, reducing the minimizer condition to `IsMinOn` for the
-- linear functional `q ↦ ⟪q, ∇ (fun x ↦ (f x).toReal) (xᵏ)⟫` over `C`.
/-  A point belongs to the canonical generalized conditional-gradient argmin set for
`g = extendedIndicator C` exactly when it is feasible and minimizes the linearized objective
`q ↦ ⟪q, ∇ (fun x ↦ (f x).toReal) (xᵏ)⟫` over `C`. -/

theorem recovered_0
    {f : E → EReal} {C : Set E} (hC : C.Nonempty) {xk p : E} :
    p ∈ generalized_conditional_gradient_argmin
        (fun x ↦ (f x).toReal) (extendedIndicator C) xk ↔
      p ∈ C ∧ IsMinOn (fun q ↦ inner ℝ q (∇ (fun x ↦ (f x).toReal) xk)) C p := by
  first
  | exact _root_.mem_generalized_conditional_gradient_argmin_extendedIndicator_iff
  | exact _root_.mem_generalized_conditional_gradient_argmin_extendedIndicator_iff (f := f) (C := C) (hC := hC) (xk := xk) (p := p)
  | solve | apply _root_.mem_generalized_conditional_gradient_argmin_extendedIndicator_iff <;> assumption

#print axioms recovered_0

theorem recovered_1
    {f : E → EReal} {C : Set E} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory
      (fun y ↦ (f y).toReal) (extendedIndicator C) x p t) :
    x 0 ∈ C := by
  first
  | exact _root_.is_conditional_gradient_trajectory_zero
  | exact _root_.is_conditional_gradient_trajectory_zero (f := f) (C := C) (x := x) (p := p) (t := t) (h := h)
  | solve | apply _root_.is_conditional_gradient_trajectory_zero <;> assumption

#print axioms recovered_1

theorem recovered_2
    {f : E → EReal} {C : Set E} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory
      (fun y ↦ (f y).toReal) (extendedIndicator C) x p t) (k : ℕ) :
    p k ∈ C ∧
      IsMinOn (fun q ↦ inner ℝ q (∇ (fun y ↦ (f y).toReal) (x k))) C (p k) ∧
      x (k + 1) = x k + (t k : ℝ) • (p k - x k) := by
  first
  | exact _root_.is_conditional_gradient_trajectory_step
  | exact _root_.is_conditional_gradient_trajectory_step (f := f) (C := C) (x := x) (p := p) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_conditional_gradient_trajectory_step <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_c6201161175a7c2de7fb4e84
