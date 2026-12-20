/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite generation of the rational function field

The rational function field `RatFunc k` is generated as a field over `k` by
the single element `X`. This gives an `Algebra.EssFiniteType` instance. The
extension is infinite-dimensional over `k`: a finite-dimensional field
extension would be algebraic, whereas `X` is transcendental over `k`.
-/

@[expose] public section

namespace RatFunc

universe u

/-- A rational function field is essentially of finite type over its coefficient field. -/
instance instEssFiniteType (k : Type u) [Field k] :
    Algebra.EssFiniteType k (RatFunc k) := by
  rw [← IntermediateField.fg_top_iff]
  simpa [Finset.coe_singleton, RatFunc.adjoin_X] using
    (IntermediateField.fg_adjoin_finset (F := k)
      ({(RatFunc.X : RatFunc k)} : Finset (RatFunc k)))

/-- A rational function field is not finite-dimensional over its coefficient field. -/
theorem not_finiteDimensional (k : Type u) [Field k] :
    ¬ FiniteDimensional k (RatFunc k) := by
  intro h
  -- Local instance justification (proof-local temporary data): expose the assumed finite-dimensionality to the algebraicity API.
  letI : FiniteDimensional k (RatFunc k) := h
  exact (Algebra.transcendental_iff_not_isAlgebraic.mp RatFunc.transcendental)
    (Algebra.IsAlgebraic.of_finite k (RatFunc k))

end RatFunc
