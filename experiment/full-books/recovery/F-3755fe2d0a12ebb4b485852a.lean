import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3755fe2d0a12ebb4b485852a




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Theorem 6.11 is `source-facing` in the Chapter 6 proximal-mapping API. Domain sampling in the
minimal proximal-transport closure identifies:

- `proximal_objective` and `prox[...]` from Definition 6.1 as the core/canonical owners,
- `prox_add_const` from Definition 6.1 as the owner-level derived invariance already upstream,
- `proximal_mapping_smul_precompose_inv_smul` from Theorem 6.12 as the nearby source-facing
  scalar transport theorem,
- `proximal_mapping_precompose_continuousAffineMap` from Theorem 6.15 as a later `bridge/view`
  generalization under stronger `InnerProductSpace` and `CompleteSpace` assumptions.

The primitive data here are therefore only `g`, `lam`, `a`, and `x`. The inverse affine map on
the right-hand side is derived from that data, so the public statement should stay directly on the
owner `prox[...]` rather than introducing any auxiliary affine wrapper or chosen package. -/

-- Proof sketch: write the proximal objective for `f(y) = g (lam • y + a)`, make the change of
-- variables `z = lam • y + a`, and use `‖y - x‖² = lam⁻² ‖z - (lam • x + a)‖²`. This identifies
-- minimizers of the two objectives, and the inverse affine change of variables transports the
-- minimizing set by `z ↦ lam⁻¹ • (z - a)`.
/-  Theorem 6.11: scaling and translation for the source-facing set-valued proximal mapping.
For `f x = g (lam • x + a)`, the proximal points of `f` at `x` are exactly the inverse affine
image of the proximal points of `z ↦ lam² g z` at `lam • x + a`. The textbook properness
hypothesis on `g` is redundant for this minimizer-set identity, so the canonical Lean statement
omits it. -/

theorem recovered_0
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (a x : E) :
    prox[fun y ↦ g (lam • y + a)] x =
      (fun z ↦ lam⁻¹ • (z - a)) ''
        prox[((lam ^ 2 : ℝ) : EReal) • g] (lam • x + a) := by
  first
  | exact _root_.proximal_mapping_scaling_translation
  | exact _root_.proximal_mapping_scaling_translation (g := g) (lam := lam) (hlam := hlam) (a := a) (x := x)
  | solve | apply _root_.proximal_mapping_scaling_translation <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_3755fe2d0a12ebb4b485852a
