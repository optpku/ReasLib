/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Projective.Finite
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso
public import Mathlib.CategoryTheory.Localization.Resolution

/-! Resolution and comparison certificates for filtered-projective models. -/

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
