/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.AssociatedGraded
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Minus
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.TwoSided.Inclusion
public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
public import ReasLib.CategoryTheory.Filtration.Derived.Forget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-to-unbounded comparisons for finite filtered functors

The bounded filtered functors are defined on full subcategories of the ordinary finite filtered
derived category.  This leaf records the canonical comparisons after forgetting boundedness.  The
source category is only preadditive; in particular, no abelian structure is imposed on finite
filtered objects merely to obtain these comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

section Finite

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.AssociatedGraded

end Plus.AssociatedGraded

namespace Minus.AssociatedGraded

end Minus.AssociatedGraded

namespace Bounded.AssociatedGraded

end Bounded.AssociatedGraded

namespace Plus.GradedPiece

end Plus.GradedPiece

namespace Plus.Forget

end Plus.Forget

namespace Minus.GradedPiece

end Minus.GradedPiece

namespace Minus.Forget

end Minus.Forget

namespace Bounded.GradedPiece

end Bounded.GradedPiece

namespace Bounded.Forget

end Bounded.Forget

end Finite

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
