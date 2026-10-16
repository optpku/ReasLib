import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3ad5cc2f46466f424c3f338b





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Proposition 4.1 is `source-facing`. Its owner abstractions already exist upstream:
the indicator notation `δ_ C` in Chapter 2, the support-function notation `σ_ C` in Chapter 2,
and `conjugate_function` in Definition 4.1. This file therefore keeps only the
indicator-conjugate identity itself. -/
-- Semantic recall: `lean_leansearch` did not surface a project-specific conjugate/support-function
-- identity, so this item keeps the faithful source-facing statements directly.

-- Proof sketch: on `C`, the indicator term vanishes, so the conjugate integrand is `y x`; outside
-- `C`, the indicator term is `⊤`, so the integrand is `⊥`. Hence the supremum over all `x`
-- agrees with the supremum over `C`.
/-  Proposition 4.1: equations (4.2) and (4.3) identify the Fenchel conjugate of the indicator
function `δ_C` with the support function `σ_C`. -/

theorem recovered_0 (C : Set E) :
    conjugate_function (δ_ C) = σ_ C := by
  first
  | exact _root_.conjugate_function_extendedIndicator_eq_support_function
  | exact _root_.conjugate_function_extendedIndicator_eq_support_function (C := C)
  | solve | apply _root_.conjugate_function_extendedIndicator_eq_support_function <;> assumption

#print axioms recovered_0

theorem recovered_1 (C : Set E)
    (y : Module.Dual ℝ E) :
    conjugate_function (δ_ C) y = (σ_ C) y := by
  first
  | exact _root_.conjugate_function_extendedIndicator_apply_eq_support_function
  | exact _root_.conjugate_function_extendedIndicator_apply_eq_support_function (C := C) (y := y)
  | solve | apply _root_.conjugate_function_extendedIndicator_apply_eq_support_function <;> assumption

#print axioms recovered_1
end



end Recovery_F_3ad5cc2f46466f424c3f338b
