import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0ceea34ce3cdebeb488af79c




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Proposition 3.6 is `source-facing` in the chapter convex-analysis API. Its owner notions are
the Chapter 2 predicate `is_convex_function` and the Chapter 3 owner set
`subdifferential_domain`; the textbook condition "subdifferentiable at every point of dom(f)" is
therefore best recorded as the inclusion `effective_domain f ⊆ subdifferential_domain f`, with the
pointwise nonemptiness view left to `[simp]` rewrites from `mem_subdifferential_domain`. -/

-- Proof sketch: for each `x ∈ effective_domain f`, the inclusion `hsub` gives
-- `x ∈ subdifferential_domain f`, hence some `g ∈ subdifferential f x`, equivalently a
-- subgradient at `x`. Applying the resulting inequalities at a convex combination of `x₀` and
-- `x₁` yields the Jensen inequality, hence convexity.
/-  Proposition 3.6: if an extended-real-valued function is subdifferentiable at every point of
its convex effective domain, then the function is convex. -/

theorem recovered_0
    {f : E → EReal} (hdom : Convex ℝ (effective_domain f))
    (hsub : effective_domain f ⊆ subdifferential_domain f) :
    is_convex_function f := by
  first
  | exact _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain
  | exact _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain (f := f) (hdom := hdom) (hsub := hsub)
  | solve | apply _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain <;> assumption

#print axioms recovered_0
end



end Recovery_F_0ceea34ce3cdebeb488af79c
