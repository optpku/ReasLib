import Mathlib.Analysis.Convex.Continuous
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Convex.SubdifferentialExistence
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.Convex.Subdifferential.Existence
import ReasLib.Analysis.Convex.Subdifferential.Bounded

universe u

open Bornology
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (f : E → EReal) (X : Set E)

/- Helper for Theorem 3.5: interior points of `effective_domain f` have a nonempty
strong-dual subdifferential. -/
#check (_root_.strongDualSubdifferential_nonempty_at_interior_point f :
  is_convex_function f → ∀ {x : E}, x ∈ interior (effective_domain f) →
    Set.Nonempty (∂ₛ f(x)))

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal)

/- Helper for Theorem 3.5: a Lipschitz bound on `closure U` bounds every subgradient over the
open set `U` by the same dual closed ball. -/
#check (_root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure f :
  (∀ y ∈ effective_domain f, f y ≠ ⊥) → ∀ {U : Set E},
    IsOpen U → closure U ⊆ interior (effective_domain f) → ∀ {L : NNReal},
      LipschitzOnWith L (fun y ↦ (f y).toReal) (closure U) →
        ∀ ⦃x : E⦄, x ∈ U → ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) L)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (f : E → EReal) (X : Set E)

/- Nonemptiness part of Theorem 3.5: if `f` is a convex extended-real-valued function and the
source text assumes
that `X` is a nonempty compact subset of `interior (dom(f))`, then the union
`⋃ x ∈ X, ∂ₛ f(x)` is nonempty. Compactness and any separate no-`⊥` hypothesis are not used for
this existence conclusion: Chapter 3 already provides subdifferential nonemptiness at interior
points from convexity alone, so the public API keeps only the source-facing assumptions that
change the statement. -/
#check (_root_.subdifferential_biUnion_nonempty_of_nonempty_subset_interior f X :
  is_convex_function f → X.Nonempty → X ⊆ interior (effective_domain f) →
    Set.Nonempty (⋃ x ∈ X, ∂ₛ f(x)))

/- Theorem 3.5 (2): if `f` is a convex extended-real-valued function that never takes the value
`⊥` on `effective_domain f`, and `X` is a compact subset of `interior (dom(f))`, then the union
`⋃ x ∈ X, ∂ₛ f(x)` is bounded in the dual norm. The boundedness conclusion does not use
`X.Nonempty`, so the public API omits that redundant source-side binder. The source text packages
this statement under the stronger properness and nonempty-compactness hypotheses; the boundedness
argument used here depends only on the displayed Chapter 3 Lipschitz/boundedness assumptions. -/
#check (_root_.subdifferential_biUnion_isBounded_of_isCompact_subset_interior f X :
  (∀ y ∈ effective_domain f, f y ≠ ⊥) → is_convex_function f →
    IsCompact X → X ⊆ interior (effective_domain f) →
      IsBounded (⋃ x ∈ X, ∂ₛ f(x)))

end
