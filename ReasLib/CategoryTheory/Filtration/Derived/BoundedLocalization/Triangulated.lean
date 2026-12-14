/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import ReasLib.CategoryTheory.Filtration.Derived.Bounded.Triangulated
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated bounded finite filtered localizations

The bounded quotient functors inherit their shift and triangulated structures from the ambient
finite filtered quotient and the corresponding full-subcategory properties.  This leaf keeps those
instances separate from the localization data and makes the three bounded variants uniform.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.Quotient

end Plus.Quotient

namespace Minus.Quotient

end Minus.Quotient

namespace Bounded.Quotient

end Bounded.Quotient

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
