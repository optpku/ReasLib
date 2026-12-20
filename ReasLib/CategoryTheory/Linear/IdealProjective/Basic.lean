/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import ReasLib.CategoryTheory.ObjectProperty.FactorThrough

@[expose] public section

/-!
# Ideal-projective objects in a linear category

@stack 0G93

An object is `I`-projective when each scalar endomorphism indexed by `I` factors through a
projective object.  This is the category-level owner; module-specific formulations are
specializations which additionally package the set of good scalars as an ideal.
-/

universe w v u

namespace CategoryTheory

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The objects whose scalar endomorphisms from `I` factor through projective objects. -/
@[stacks 0G93 "ideal-projectivity in a linear category"]
def idealProjective (I : Ideal R) : ObjectProperty C :=
  fun X ↦ ∀ a : I, (isProjective C).factorThru ((a : R) • 𝟙 X)

end CategoryTheory
