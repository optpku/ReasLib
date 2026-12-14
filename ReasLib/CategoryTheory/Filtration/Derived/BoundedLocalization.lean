/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Bounded
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded localizations of finite filtered complexes

The three quotient functors are concrete lifts into full subcategories of the finite filtered
derived category.  Their universal outgoing lifts live in `BoundedLocalization.Lift`, while
triangulated structures live in `BoundedLocalization.Triangulated`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty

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
