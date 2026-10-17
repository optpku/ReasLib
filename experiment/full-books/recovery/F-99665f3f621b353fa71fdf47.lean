import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_99665f3f621b353fa71fdf47



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Proposition 5.10 is `source-facing`: it lowers the strong-convexity modulus for the Chapter 5
owner `is_strongly_convex_function`. The canonical core owner remains
`StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)` from `Definition_5_16`, so the
proof should bridge through that owner and reuse mathlib's `StrongConvexOn.mono` instead of
duplicating the owner API locally. -/

/-  Proposition 5.10: if an extended-real-valued function is `σ₁`-strongly convex, then it is
also `σ₂`-strongly convex for every smaller positive modulus `σ₂ < σ₁`. -/

theorem is_strongly_convex_function.recovered_0
    {f : E → EReal} {σ₁ σ₂ : ℝ} (hf : is_strongly_convex_function f σ₁)
    (hσ₂ : 0 < σ₂) (hσ₂σ₁ : σ₂ < σ₁) :
    is_strongly_convex_function f σ₂ := by
  first
  | exact _root_.is_strongly_convex_function.mono
  | exact _root_.is_strongly_convex_function.mono (f := f) (σ₁ := σ₁) (σ₂ := σ₂) (hf := hf) (hσ₂ := hσ₂) (hσ₂σ₁ := hσ₂σ₁)
  | solve | apply _root_.is_strongly_convex_function.mono <;> assumption

#print axioms is_strongly_convex_function.recovered_0
end



end Recovery_F_99665f3f621b353fa71fdf47
