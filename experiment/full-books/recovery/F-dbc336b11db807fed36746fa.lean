import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dbc336b11db807fed36746fa






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → EReal}

open scoped Gradient

local notation "f₀" => fun y ↦ EReal.toReal (f y)
local notation "F" => composite_model_objective f g
local notation "F_opt" => generalized_conditional_gradient_optimal_value f g

/- Domain sampling for this item uses the Chapter 13 owners already present in the project.
This lemma is `source-facing`, but its owner layer is already canonical in the chapter:

- `generalized_conditional_gradient_norm` from Text 13.2, written `S[f, g](x)`, is the chapter's
  canonical gap owner as the supremum of generalized gap values;
- `generalized_conditional_gradient_optimal_value` from Assumption 13.1 is the canonical optimal
  value owner, defined as `sInf (Set.range (composite_model_objective f g))`;
- `composite_model_objective` is the chapter owner for the source objective `F`;
- `convexOn_toReal_of_is_convex_function` is the Chapter 2 bridge from convex extended-real data
  to the real-valued restriction used by the gradient term.

The optimizer set is derived existence data, not primitive input for this bound: once the
right-hand side is phrased with the canonical infimum owner
`generalized_conditional_gradient_optimal_value f g`, optimizer attainment is mathematically
redundant in the public API. The proof only needs base-point finiteness and differentiability
data at `x`, not a global inclusion `effective_domain g ⊆ effective_domain f`, so the public
statement records `x ∈ effective_domain f` directly. By contrast, the Chapter 2 bridge from
`is_convex_function f` to convexity of `fun y ↦ (f y).toReal` genuinely uses the honest
global no-`⊥` hypothesis on `f`, so the theorem states that assumption directly rather than
disguising it as a domain-restricted variant. -/

-- Proof sketch: since `S[f₀, g](x)` is the supremum of all generalized gap
-- values at `x`, it dominates the gap value obtained at any comparison point `y`. Expand that
-- value with `generalized_conditional_gradient_gap_objective_apply`, use convexity of the
-- finite-valued restriction `f₀` on `effective_domain f` together with the explicit base-point
-- finiteness hypothesis `hx_f` to bound the inner-product term from below by
-- `F x - F y`, and conclude by comparing `F_opt = sInf (Set.range F)` with `F y`.
/-  Helper for Lemma 13.12: convexity of the finite-valued restriction `f₀` gives the supporting
hyperplane inequality at the base point `x`. -/

lemma recovered_0
    {x y : E}
    (hf_ne_bot : ∀ z, f z ≠ ⊥)
    (hf_convex : is_convex_function f)
    (hx_f : x ∈ effective_domain f)
    (hx_diff : DifferentiableAt ℝ f₀ x)
    (hy_f : y ∈ effective_domain f) :
    (f y).toReal ≥ (f x).toReal + inner ℝ (∇ f₀ x) (y - x) := by
  first
  | exact _root_.convex_support_toReal_at_basepoint
  | exact _root_.convex_support_toReal_at_basepoint (x := x) (y := y) (hf_ne_bot := hf_ne_bot) (hf_convex := hf_convex) (hx_f := hx_f) (hx_diff := hx_diff) (hy_f := hy_f)
  | solve | apply _root_.convex_support_toReal_at_basepoint <;> assumption

#print axioms recovered_0

lemma recovered_1
    {x : E}
    (hf_ne_bot : ∀ z, f z ≠ ⊥)
    (hf_convex : is_convex_function f)
    (hx_f : x ∈ effective_domain f)
    (hx_diff : DifferentiableAt ℝ f₀ x)
    (hx : x ∈ effective_domain g)
    (y : E) :
    F x - generalized_conditional_gradient_gap_objective f₀ g x y ≤ F y := by
  first
  | exact _root_.objective_minus_gap_le_objective_value
  | exact _root_.objective_minus_gap_le_objective_value (x := x) (hf_ne_bot := hf_ne_bot) (hf_convex := hf_convex) (hx_f := hx_f) (hx_diff := hx_diff) (hx := hx) (y := y)
  | solve | apply _root_.objective_minus_gap_le_objective_value <;> assumption

#print axioms recovered_1

lemma recovered_2
    (x y : E) :
    generalized_conditional_gradient_gap_objective f₀ g x y ≤ S[f₀, g](x) := by
  first
  | exact _root_.gap_objective_le_conditional_gradient_norm
  | exact _root_.gap_objective_le_conditional_gradient_norm (x := x) (y := y)
  | solve | apply _root_.gap_objective_le_conditional_gradient_norm <;> assumption

#print axioms recovered_2

theorem recovered_3
    {x : E}
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_convex : is_convex_function f)
    (hx_f : x ∈ effective_domain f)
    (hx_diff : DifferentiableAt ℝ f₀ x)
    (hx : x ∈ effective_domain g) :
    S[f₀, g](x) ≥ F x - F_opt := by
  first
  | exact _root_.generalized_conditional_gradient_gap_ge_objective_gap
  | exact _root_.generalized_conditional_gradient_gap_ge_objective_gap (x := x) (hf_ne_bot := hf_ne_bot) (hf_convex := hf_convex) (hx_f := hx_f) (hx_diff := hx_diff) (hx := hx)
  | solve | apply _root_.generalized_conditional_gradient_gap_ge_objective_gap <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_dbc336b11db807fed36746fa
