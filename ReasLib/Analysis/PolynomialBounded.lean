/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Polynomial bounds for nonnegative functions

A function is polynomially bounded by another if evaluating a real polynomial at
the second function gives a pointwise upper bound for the first. The same polynomial
witness gives a bound after both functions are precomposed with any map.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 1.3.
-/

universe u v

@[expose] public section

namespace Function

/-- A function `f : S → NNReal` is polynomially bounded by `g : S → NNReal` when
there is a real polynomial whose evaluation at `g s` dominates `f s` for every `s`. -/
def PolynomiallyBoundedBy {S : Type u} (f g : S → NNReal) : Prop :=
  ∃ φ : Polynomial ℝ, ∀ s : S, (f s : ℝ) ≤ φ.eval (g s : ℝ)

/-- Expanding polynomial boundedness exposes its polynomial witness and pointwise bound. -/
theorem polynomiallyBoundedBy_iff
    {S : Type u} {f g : S → NNReal} :
    Function.PolynomiallyBoundedBy f g ↔
      ∃ φ : Polynomial ℝ, ∀ s : S, (f s : ℝ) ≤ φ.eval (g s : ℝ) :=
  Iff.rfl

namespace PolynomiallyBoundedBy

/-- Precomposition of the domain preserves polynomial boundedness. -/
theorem comp_right
    {S : Type u} {T : Type v} {f g : S → NNReal}
    (hfg : Function.PolynomiallyBoundedBy f g) (u : T → S) :
    Function.PolynomiallyBoundedBy (f ∘ u) (g ∘ u) := by
  rcases hfg with ⟨φ, hφ⟩
  exact ⟨φ, fun t ↦ hφ (u t)⟩

end PolynomiallyBoundedBy

end Function

end
