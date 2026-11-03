/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact functors on bounded-below cohomology-in subcategories

This leaf owns the generic restriction of an exact derived functor to the
bounded-below objects whose cohomology satisfies a chosen object property.
The coefficient relation is an explicit argument, so ringed-site instances
can specialize it without rebuilding the derived-category infrastructure.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived.Plus.CohomologyIn

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{w₂} B]

end CategoryTheory.ExactFunctor.Derived.Plus.CohomologyIn

end
