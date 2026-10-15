import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_053d4a3c880ca0d3e37013d6



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Proof sketch: apply `geometric_hahn_banach_closed_point` to the closed convex set `C` and the
-- point `y ∉ C`, obtaining a continuous linear functional `p` and a real number `α` with
-- `p x < α < p y` for all `x ∈ C`. Choose `x₀ ∈ C`; if `p = 0`, then `0 < α < 0`, impossible, so
-- `p ≠ 0`. Finally weaken the strict inequality on `C` to `p x ≤ α`.
/-  Theorem 2.11: strict separation theorem. A nonempty closed convex set in a real inner product
space and a point outside it can be strictly separated by a nonzero continuous linear functional. -/

theorem recovered_0 {C : Set E} {y : E} (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∃ α : ℝ, p y > α ∧ ∀ x ∈ C, p x ≤ α := by
  first
  | exact _root_.strict_separation_closed_convex_point
  | solve | apply _root_.strict_separation_closed_convex_point <;> assumption

#print axioms recovered_0
end



end Recovery_F_053d4a3c880ca0d3e37013d6
