module
public import Mathlib


public import ReasLib.Analysis.Convex.Conjugate

@[expose] public section

universe u

/- Definition 4.1: the conjugate function `f*` of an extended-real-valued function `f` is the
extended-real-valued function on the dual space `E* = Module.Dual ℝ E` sending `y` to the
supremum of the values `y x - f x` over all `x : E`. -/
#check (conjugate_function : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E],
    (E → EReal) → Module.Dual ℝ E → EReal)

/- Definition 4.1: evaluating the conjugate function at `y` gives the supremum of the dual
pairing minus `f` over all points of `E`. -/
#check (conjugate_function_apply : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (y : Module.Dual ℝ E),
    conjugate_function f y = sSup (Set.range fun x : E ↦ (y x : EReal) - f x))

/-- Textbook postfix notation for the primal-space Fenchel conjugate. -/
postfix:max "∗" => conjugate_function_primal
