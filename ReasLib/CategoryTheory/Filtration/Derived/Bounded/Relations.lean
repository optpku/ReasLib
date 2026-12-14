/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relations between bounded finite filtered derived categories

The three boundedness presentations are full subcategories of the same finite filtered derived
category.  This leaf owns their membership characterizations and canonical inclusion functors;
the underlying bounded properties remain in `Derived.Bounded`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Bounded

end Bounded

namespace Bounded.canonicalProperty

end Bounded.canonicalProperty

namespace Plus

end Plus

namespace Plus.canonicalProperty

end Plus.canonicalProperty

namespace Plus

end Plus

namespace Minus

end Minus

namespace Minus.canonicalProperty

end Minus.canonicalProperty

namespace Minus

end Minus

namespace Bounded

namespace ToPlus

end ToPlus

namespace ToMinus

end ToMinus

end Bounded

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
