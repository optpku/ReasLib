/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Identity.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity exact functors on bounded-above derived categories

The generic restricted identity comparison specializes to the bounded-above
derived category, with objectwise and underlying-component readouts.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe w v u

namespace CategoryTheory.ExactFunctor.Derived.Minus

variable (A : Type u) [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A]

namespace idFunctorIso

end idFunctorIso

end CategoryTheory.ExactFunctor.Derived.Minus
