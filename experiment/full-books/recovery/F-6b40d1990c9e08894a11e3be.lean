import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6b40d1990c9e08894a11e3be



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

/- Proposition 6.2.1 is `source-facing` in the Chapter 6 proximal-operator API. Domain sampling in
the minimal closure identifies the owner abstractions already upstream:

- `prox[...]` and `proximal_objective` from Definition 6.1 as the `core/canonical` owners,
- `mem_proximal_mapping_iff` as the canonical minimizer-set view,
- `prox_add_const` as the owner-level theorem showing additive real constants are derived data for
  proximal mappings.

The public source-facing data are only the constant value `c` and the base point `x`. The
zero-objective computation is the canonical special case of that source-facing statement, so it
should appear as a small companion theorem rather than as a parallel wrapper API. -/

-- Proof sketch: rewrite proximal membership for the zero function as global minimality of the
-- quadratic term. Evaluating at `x` forces the quadratic value at `u` to vanish, hence `u = x`;
-- conversely, the quadratic term is always nonnegative, so `x` is a minimizer.
/-  The proximal mapping of the zero function is the singleton containing the base point. -/

theorem recovered_0 (x : E) :
    prox[0] x = {x} := by
  first
  | exact _root_.prox_zero_eq_singleton
  | exact _root_.prox_zero_eq_singleton (x := x)
  | solve | apply _root_.prox_zero_eq_singleton <;> assumption

#print axioms recovered_0

theorem recovered_1 (c : ℝ) (x : E) :
    prox[fun _ ↦ (c : EReal)] x = {x} := by
  first
  | exact _root_.prox_const_eq_singleton
  | exact _root_.prox_const_eq_singleton (c := c) (x := x)
  | solve | apply _root_.prox_const_eq_singleton <;> assumption

#print axioms recovered_1
end



end Recovery_F_6b40d1990c9e08894a11e3be
