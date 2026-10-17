import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c1759310e5dfee681092e83c




-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Proposition 6.2.2 is `source-facing` in the Chapter 6 proximal API. Domain sampling in the
minimal closure identifies the upstream owner abstractions:

- `prox[...]` and `proximal_objective` from Definition 6.1 as the `core/canonical` owners,
- `prox_eq_of_proximal_objective_eq_pos_mul_add_const` as the canonical objective-comparison API,
- `prox_add_const` as the owner-level theorem showing additive real constants are derived data,
- `prox_const_eq_singleton` from Proposition 6.2.1 as the constant-function computation,
- mathlib's `innerSL ℝ a` as the canonical owner of the rank-one functional `u ↦ ⟪a, u⟫`.

The primitive source-facing data for the proximal formula are only the linear coefficient `a` and
the base point `x`. The affine offset `b` is derived API because `prox_add_const` already removes
finite real constants from the objective. The completed-square constant is also derived proof data,
so the refinement should keep the normalized linear theorem as the main entry and recover the
affine `+ b` form only as a thin companion. -/

-- Proof sketch: rewrite the proximal objective for `u ↦ ⟪a, u⟫` as the proximal objective of a
-- constant function at the shifted base point `x - a` by completing the square, then conclude
-- with the owner comparison theorem plus Proposition 6.2.1.
/-  Proposition 6.2.2: for the linear functional `u ↦ ⟪a, u⟫_ℝ`, the proximal mapping at `x` is
the singleton `{x - a}`. Equivalently, the proximal operator of this rank-one functional
translates `x` by `-a`. -/

theorem recovered_0 (a x : E) :
    prox[fun u ↦ ((⟪a, u⟫ : ℝ) : EReal)] x = {x - a} := by
  first
  | exact _root_.prox_inner_eq_singleton_sub
  | exact _root_.prox_inner_eq_singleton_sub (a := a) (x := x)
  | solve | apply _root_.prox_inner_eq_singleton_sub <;> assumption

#print axioms recovered_0

theorem recovered_1 (a x : E) (b : ℝ) :
    prox[fun u ↦ ((⟪a, u⟫ + b : ℝ) : EReal)] x = {x - a} := by
  first
  | exact _root_.prox_inner_add_const_eq_singleton_sub
  | exact _root_.prox_inner_add_const_eq_singleton_sub (a := a) (x := x) (b := b)
  | solve | apply _root_.prox_inner_add_const_eq_singleton_sub <;> assumption

#print axioms recovered_1
end



end Recovery_F_c1759310e5dfee681092e83c
