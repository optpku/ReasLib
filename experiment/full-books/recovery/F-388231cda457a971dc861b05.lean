import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_388231cda457a971dc861b05





-- Declarations for this item will be appended below by the statement pipeline.

section

open Set

/-
Theorem 3.20 lives at the one-variable calculus owner layer. Its main statement is already the
canonical mathlib chain rule `HasDerivAt.comp_hasDerivWithinAt`; the textbook right-endpoint
formula for `derivWithin` is only a thin `bridge/view` consequence of that owner theorem together
with `HasDerivWithinAt.derivWithin` and `uniqueDiffWithinAt_Ici`.
-/
recall HasDerivAt.comp_hasDerivWithinAt
recall HasDerivWithinAt.derivWithin
recall uniqueDiffWithinAt_Ici

/-  Right-derivative formula companion to the canonical chain rule at a left endpoint. -/

theorem recovered_0 {f g : ℝ → ℝ} {a f' g' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici a) a) (hg : HasDerivAt g g' (f a)) :
    derivWithin (g ∘ f) (Ici a) a = g' * f' := by
  first
  | exact _root_.derivWithin_comp_right_endpoint
  | solve | apply _root_.derivWithin_comp_right_endpoint <;> assumption

#print axioms recovered_0
end



end Recovery_F_388231cda457a971dc861b05
