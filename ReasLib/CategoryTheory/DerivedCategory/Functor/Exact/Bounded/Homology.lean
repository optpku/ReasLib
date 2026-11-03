/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
import Mathlib.CategoryTheory.CatCommSq
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of bounded exact derived functors

Exact functors on bounded-below, bounded-above, and bounded derived categories
commute naturally with homology.  The comparison components are inherited
directly from the ambient derived category, so downstream code need not pass
through the full-subcategory inclusions or manage associators.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

namespace Plus

namespace homologyFunctorIso

end homologyFunctorIso

end Plus

namespace Minus

namespace homologyFunctorIso

end homologyFunctorIso

end Minus

namespace Bounded

namespace homologyFunctorIso

end homologyFunctorIso

end Bounded

end CategoryTheory.ExactFunctor.Derived
