import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_11
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3416a2b275385395678a6ac7



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable (C : Set E)

/- Definition 1.11: a subset of a real vector space is convex in the textbook sense precisely when
it satisfies the canonical mathlib predicate `Convex ℝ C`. -/
#check Convex ℝ C

-- Proof sketch: rewrite the claim using `convex_iff_add_mem`; specialize the two coefficients to
-- `t` and `1 - t`, and use the interval hypothesis `t ∈ [0,1]` to obtain the required
-- nonnegativity assumptions.
/-  A subset of a real vector space is convex exactly when it contains every combination
`t • x + (1 - t) • y` of its points with `t ∈ [0,1]`. -/

theorem recovered_0 :
    Convex ℝ C ↔
      ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t • x + (1 - t) • y ∈ C := by
  first
  | exact _root_.convex_iff_smul_add_sub_mem
  | solve | apply _root_.convex_iff_smul_add_sub_mem <;> assumption

#print axioms recovered_0
end



end Recovery_F_3416a2b275385395678a6ac7
