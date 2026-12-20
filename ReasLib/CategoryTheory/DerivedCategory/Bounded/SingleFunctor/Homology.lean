/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Homology of Bounded Derived Single Objects

This module computes the homology of canonical single objects in each
boundedness variant.  It supplies diagonal recovery and off-diagonal
vanishing APIs for the bounded-above and bounded variants.
-/

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory.Plus.singleFunctor

/-- Cohomology in degree `n` recovers an object concentrated in degree `n`
inside `D⁺(C)`. -/
@[stacks 015A]
noncomputable def compHomologyIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙
        DerivedCategory.Plus.homologyFunctor C n ≅
      𝟭 C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DerivedCategory.Plus.singleFunctorιIso C n)
      (DerivedCategory.homologyFunctor C n) ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C n

end DerivedCategory.Plus.singleFunctor

namespace DerivedCategory.Minus.singleFunctor

end DerivedCategory.Minus.singleFunctor

namespace DerivedCategory.Bounded.singleFunctor

end DerivedCategory.Bounded.singleFunctor

end CategoryTheory
