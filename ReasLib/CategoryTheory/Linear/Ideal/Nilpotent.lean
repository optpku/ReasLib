/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Nilpotent ideal actions in a linear category

This file owns the category-level notion that every element of an ideal acts nilpotently on an
object.  The definition is independent of modules, derived categories, and completeness, so it can
also be reused for complexes, graded objects, and other linear categories.
@stack 091W
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace Ideal

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- An ideal acts nilpotently on an object when each of its elements induces a nilpotent scalar
endomorphism. -/
@[stacks 091W "nilpotent ideal action on an object"]
def IsNilpotentOn (I : Ideal R) (X : C) : Prop :=
  ∀ r : I, IsNilpotent (End.of ((r : R) • 𝟙 X))

end Ideal
