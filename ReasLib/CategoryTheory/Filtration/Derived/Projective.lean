/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Projective.Resolution
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! Bounded-above filtered-projective models for the finite filtered derived category. -/

@[expose] public section
open CategoryTheory
noncomputable section
universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Minus.FilteredProjective

end Minus.FilteredProjective
end CategoryTheory.DecreasingFilteredObject.FiniteDerived
