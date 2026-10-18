import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_40
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a60589c3b1af2eab28cdcc07






-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Corollary 6.40 is `source-facing` for the proximal-operator chapter. Domain sampling in the
minimal closure checks the same owner stack already used upstream:

- `prox[f]`, `proximal_objective_apply`, and `mem_proximal_mapping_iff` from Definition 6.1 for
  the proximal owner and its minimizer view;
- `is_convex_function_iff_segment_ineq` and
  `combo_mem_effective_domain_of_is_convex_function` from Definition 2.7 for the convex segment
  argument on the effective domain;
- Theorem 6.39 only as a stronger inner-product bridge, not as the owner abstraction here.

The primitive data are therefore only `f`, properness, convexity, and the base point `x`. Since
the strong-dual bridge would force an unnecessary `InnerProductSpace` assumption, this file keeps
the weaker normed-space formulation directly on the owner set `prox[f]` and the minimizer
predicate `IsMinOn`. The textbook fixed-point statement `x = prox_f(x)` is therefore rendered
canonically as the singleton identity `prox[f] x = {x}` rather than by introducing a parallel
single-valued proximal operator. -/

-- Proof sketch: for `→`, if `x` globally minimizes `f`, then `x` minimizes the proximal
-- objective at `x`, and any other proximal point `u` would satisfy
-- `f u + (1 / 2) ‖u - x‖² ≤ f x ≤ f u`, forcing `u = x`. For `←`, the singleton hypothesis gives
-- that `x` minimizes the proximal objective at `x`. If `f y < f x`, convexity along the segment
-- from `x` to `y` and the proximal optimality inequality at `x` produce
-- `f x ≤ f y + (t / 2) ‖y - x‖²` for every sufficiently small `t > 0`, a contradiction.
/-  Corollary 6.40: for a proper convex extended-real-valued function, a point `x` is a global
minimizer of `f` if and only if `x` is a fixed point of the proximal mapping, expressed in the
chapter's set-valued API as `prox[f] x = {x}`. -/

theorem recovered_0
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x : E) :
    IsMinOn f Set.univ x ↔ prox[f] x = {x} := by
  first
  | exact _root_.isMinOn_univ_iff_prox_eq_singleton_self
  | exact _root_.isMinOn_univ_iff_prox_eq_singleton_self (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.isMinOn_univ_iff_prox_eq_singleton_self <;> assumption

#print axioms recovered_0
end



end Recovery_F_a60589c3b1af2eab28cdcc07
