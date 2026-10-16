import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_14e8b5bec2c7c3670f6d3143



-- Declarations for this item will be appended below by the statement pipeline.

/- Definition 7.2 is recall-only in the Chapter 7 symmetry API. The `core/canonical` owner
abstraction is mathlib's `Function.Even`; the textbook identity `f x = f (-x)` is a thin
`bridge/view` reformulation of that owner, not a second definition. -/
recall Function.Even

/-  Evenness of an extended-real-valued function on `ℝⁿ` is exactly the textbook identity
`f x = f (-x)` for every `x`. -/

theorem recovered_0 {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    Function.Even f ↔ ∀ x, f x = f (-x) := by
  first
  | exact _root_.function_even_iff_forall_eq_neg
  | solve | apply _root_.function_even_iff_forall_eq_neg <;> assumption

#print axioms recovered_0



end Recovery_F_14e8b5bec2c7c3670f6d3143
