import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e48778ade4d742558eab68d3




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Theorem 6.12 is `source-facing` in the Chapter 6 proximal-mapping API. Domain sampling in the
minimal scaling-transport closure identifies:

- `prox[...]` and `proximal_objective` from Definition 6.1 as the `core/canonical` owners,
- `proximal_mapping_scaling_translation` from Theorem 6.11 as the direct upstream transport
  theorem of the same kind,
- `proximal_mapping_precompose_continuousAffineMap` from Theorem 6.15 as the later stronger
  `bridge/view` generalization.

The primitive data here are only `g`, `lam`, and `x`. The inverse-scaling formula is therefore a
specialization of the existing Chapter 6 transport theorem, not a second owner-level minimizer
comparison API. -/

-- Proof sketch: specialize Theorem 6.11 with scale `lam⁻¹`, zero translation, and the objective
-- `g' z = λ g z`. This gives the required proximal transport immediately, up to rewriting the
-- transported scaled objective `((lam⁻¹)^2 • g')` pointwise to `z ↦ g z / λ`.
/-  Theorem 6.12: for the scaled pullback `f y = λ g (λ⁻¹ • y)`, the proximal set of `f` at `x`
is the scalar multiple by `λ` of the proximal set of `z ↦ g z / λ` at `λ⁻¹ • x`. This is the
chapter's set-valued formulation of the textbook identity
`prox_f(x) = λ prox_{g / λ}(x / λ)`. The textbook properness hypothesis on `g` is redundant for
this minimizer-set identity, so the canonical Lean statement omits it. -/

theorem recovered_0
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (x : E) :
    prox[fun y : E ↦ (lam : EReal) * g (lam⁻¹ • y)] x =
      lam • prox[fun z : E ↦ g z / (lam : EReal)] (lam⁻¹ • x) := by
  first
  | exact _root_.proximal_mapping_smul_precompose_inv_smul
  | exact _root_.proximal_mapping_smul_precompose_inv_smul (g := g) (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.proximal_mapping_smul_precompose_inv_smul <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_e48778ade4d742558eab68d3
