import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_77d2bb62e25c8e6fd0d2073d




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Pointwise RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 6.13 is `source-facing` in the Chapter 6 proximal-operator API. Domain sampling in the
minimal closure separates the layers as follows:

- `source-facing`: this theorem, stated directly on the proximal owner `prox[...]`;
- `core/canonical`: `proximal_objective`, `prox[...]`, `prox_add_const`, and
  `prox_eq_of_proximal_objective_eq_pos_mul_add_const` from Definition 6.1;
- `bridge/view`: the nearby proximal transport theorems
  `proximal_mapping_scaling_translation` and
  `proximal_mapping_smul_precompose_inv_smul`.

The primitive data here are only the objective `g`, the quadratic coefficient `c`, the linear
perturbation vector `a`, and the base point `x`. Additive constants are already handled by the
owner-level API, so they should not remain primitive data in the main public statement. The public
statement therefore stays directly on `prox[...]`, with the completed-square identity used only in
the proof rather than via a local wrapper around the transformed objective. -/

-- Proof sketch: expand the proximal objective for the quadratic perturbation, combine the two
-- quadratic terms into `((c + 1) / 2) * ‖u - ((c + 1)⁻¹ • (x - a))‖^2` up to an additive
-- constant, and then factor out the positive scalar `c + 1`. The resulting minimization problem
-- is exactly the
-- proximal objective for the scaled function `u ↦ (1 / (c + 1)) g u` at
-- `((c + 1)⁻¹) • (x - a)`.
/-  Theorem 6.13: quadratic perturbation for the source-facing proximal mapping. For
`f u = g u + (c / 2) ‖u‖² + ⟪a, u⟫` with `c > -1`, the proximal points of `f` at `x` are exactly
the proximal points of the scaled function `u ↦ (1 / (c + 1)) g u` at the shifted base point
`((c + 1)⁻¹) • (x - a)`. The textbook properness hypothesis on `g` is redundant for this
minimizer-set identity, the additive constant term is already covered upstream by `prox_add_const`,
and the textbook condition `c > 0` is stronger than needed: the completed-square argument only
requires `c + 1 > 0`. -/

theorem recovered_0
    (g : E → EReal) (c : ℝ) (hc : -1 < c) (a x : E) :
    prox[g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)] x =
      prox[((c + 1)⁻¹ : EReal) • g] (((c + 1)⁻¹) • (x - a)) := by
  first
  | exact _root_.proximal_mapping_quadratic_perturbation
  | exact _root_.proximal_mapping_quadratic_perturbation (g := g) (c := c) (hc := hc) (a := a) (x := x)
  | solve | apply _root_.proximal_mapping_quadratic_perturbation <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_77d2bb62e25c8e6fd0d2073d
