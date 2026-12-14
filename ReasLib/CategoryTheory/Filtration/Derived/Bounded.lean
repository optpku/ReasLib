/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded Finite Filtered Derived Categories

These are the full subcategories of the finite filtered derived category detected by the standard
t-structure after applying derived associated graded.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe v u

namespace CategoryTheory

namespace DecreasingFilteredObject

namespace FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus

end Plus

namespace Minus

end Minus

namespace Bounded

end Bounded

end FiniteDerived

end DecreasingFilteredObject

end CategoryTheory
