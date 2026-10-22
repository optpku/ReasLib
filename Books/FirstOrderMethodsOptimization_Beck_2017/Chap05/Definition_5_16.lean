import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import Mathlib.Analysis.Convex.Strong
import Mathlib.Data.EReal.Operations
import ReasLib.Analysis.Convex.StrongConvexity

-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 5.16 -/
#check (is_strongly_convex_function : (E → EReal) → ℝ → Prop)

/- Definition 5.16 -/
#check (is_strongly_convex_function_iff_strongConvexOn_toReal :
  ∀ {f : E → EReal} {σ : ℝ},
    is_strongly_convex_function f σ ↔
      0 < σ ∧
        (∀ x, f x ≠ ⊥) ∧
        StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))

/-- The source-facing strong-convexity class exposes the canonical `StrongConvexOn` owner
abstraction on the real-valued restriction to the effective domain. -/
theorem strongConvexOn_toReal_of_is_strongly_convex_function
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) :=
  (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf).2.2

/-- A strongly convex extended-real-valued function has convex effective domain. -/
theorem is_strongly_convex_function.convex_effective_domain
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    Convex ℝ (effective_domain f) :=
  (strongConvexOn_toReal_of_is_strongly_convex_function hf).1

end
