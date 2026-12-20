/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Total complexes and the flip functor

Mathlib constructs totals of `K.flip`, but the object of `flipFunctor` is deliberately not
transparent enough for typeclass search to reuse that instance.  This file provides the
canonical functor-object bridge.
-/

@[expose] public section

open CategoryTheory

universe v u w₁ w₂ w

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {J : Type w}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c : ComplexShape J}
variable [TotalComplexShape c₁ c₂ c] [TotalComplexShape c₂ c₁ c]
variable [TotalComplexShapeSymmetry c₁ c₂ c]

/-- Typeclass-search bridge from a total of `K` to a total of the object obtained by applying
the flip functor to `K`. -/
@[stacks 0130 "total existence after flipping a double complex"]
instance flipFunctor_obj_hasTotal
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c] :
    ((flipFunctor C c₁ c₂).obj K).HasTotal c :=
  inferInstanceAs (K.flip.HasTotal c)

section Functor

variable [DecidableEq J]
variable [∀ K : HomologicalComplex₂ C c₁ c₂, K.HasTotal c]
variable [∀ K : HomologicalComplex₂ C c₂ c₁, K.HasTotal c]

end Functor

end HomologicalComplex₂
