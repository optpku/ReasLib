module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Fenchel conjugate

The Fenchel conjugate of an extended-real-valued function on a real vector space, together with
its primal realization on an inner product space.
-/

universe u

open InnerProductSpace (toDualMap)

@[expose] public section Dual

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The Fenchel conjugate of an extended-real-valued function `f` on a real vector space `E`,
the extended-real-valued function on the algebraic dual `Module.Dual ℝ E` that sends a dual
vector `y` to the supremum of `y x - f x` over all `x : E`. -/
public noncomputable def conjugate_function (f : E → EReal) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup (Set.range fun x : E ↦ (y x : EReal) - f x)

/-- Evaluating the Fenchel conjugate of `f` at a dual vector `y` gives the supremum of the
dual pairing `y x` minus `f x` over all `x : E`. -/
public theorem conjugate_function_apply (f : E → EReal) (y : Module.Dual ℝ E) :
    conjugate_function f y = sSup (Set.range fun x : E ↦ (y x : EReal) - f x) :=
  rfl

end Dual

@[expose] public section Primal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal realization of the Fenchel conjugate on an inner product space, obtained by
evaluating the conjugate along the Riesz identification `toDualMap ℝ E` of `E` with its dual. -/
public noncomputable abbrev conjugate_function_primal (f : E → EReal) : E → EReal :=
  fun x ↦ conjugate_function f (toDualMap ℝ E x)

/-- Evaluating the primal realization of the Fenchel conjugate at `x` is the conjugate of `f`
at the dual vector corresponding to `x`. -/
public theorem conjugate_function_primal_apply (f : E → EReal) (x : E) :
    conjugate_function_primal f x = conjugate_function f (toDualMap ℝ E x) :=
  rfl

end Primal
