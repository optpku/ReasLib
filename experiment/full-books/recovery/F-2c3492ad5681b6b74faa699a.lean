import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2c3492ad5681b6b74faa699a




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Proposition 5.13 is `source-facing`: the textbook function is
`x ↦ ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x`. The chapter already owns this layer through
`is_strongly_convex_function`, while the real-valued statement
`StrongConvexOn C 1 (fun x ↦ ‖x‖ ^ (2 : ℕ) / 2)` is the canonical `bridge/view` companion used
downstream. -/

/-  Proposition 5.13: on a convex set `C` in a real inner product space, the extended-real-valued
function `x ↦ ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x` is `1`-strongly convex. -/

theorem recovered_0
    (C : Set E) (hC : Convex ℝ C) :
    is_strongly_convex_function
      (fun x : E ↦ ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x)
      1 := by
  first
  | exact _root_.half_squared_norm_add_indicator_is_one_strongly_convex_function
  | exact _root_.half_squared_norm_add_indicator_is_one_strongly_convex_function (C := C) (hC := hC)
  | solve | apply _root_.half_squared_norm_add_indicator_is_one_strongly_convex_function <;> assumption

#print axioms recovered_0

theorem recovered_1
    (C : Set E) (hC : Convex ℝ C) :
    StrongConvexOn C 1 (fun x : E ↦ ‖x‖ ^ (2 : ℕ) / 2) := by
  first
  | exact _root_.half_squared_norm_is_one_strongly_convex_on
  | exact _root_.half_squared_norm_is_one_strongly_convex_on (C := C) (hC := hC)
  | solve | apply _root_.half_squared_norm_is_one_strongly_convex_on <;> assumption

#print axioms recovered_1
end



end Recovery_F_2c3492ad5681b6b74faa699a
