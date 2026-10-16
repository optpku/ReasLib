import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2f69f88493fc53566449df03




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Proposition 4.2 is `source-facing` in the chapter conjugacy API. The `core/canonical` owners
for properness and Fenchel conjugation are already Chapter 2's
`IsProperExtendedRealFunction` and Definition 4.1's `conjugate_function`, so this file keeps only
the source-facing inequality and reuses those owners directly. -/
recall IsProperExtendedRealFunction
recall conjugate_function
recall conjugate_function_apply

-- Proof sketch: evaluate the defining supremum of `conjugate_function f y` at `x`, then rearrange
-- the resulting inequality in `EReal`.
/-  Proposition 4.2: Fenchel's inequality. For a proper extended-real-valued function `f`, the sum
of `f x` and its conjugate at `y` dominates the dual pairing `⟨y, x⟩`, written here as `y x`. -/

theorem recovered_0 (f : E → EReal) (x : E) (y : Module.Dual ℝ E)
    (hproper : IsProperExtendedRealFunction f) :
    f x + conjugate_function f y ≥ (y x : EReal) := by
  first
  | exact _root_.fenchel_inequality
  | exact _root_.fenchel_inequality (f := f) (x := x) (y := y) (hproper := hproper)
  | solve | apply _root_.fenchel_inequality <;> assumption

#print axioms recovered_0
end



end Recovery_F_2f69f88493fc53566449df03
