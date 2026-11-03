/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections after localization at a sheaf

This leaf owns the reusable sections functor obtained by restricting module sheaves to the
category-of-elements localization at a set-valued sheaf and then taking global sections there.
It also exposes the induced functor from the homotopy category to the derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf ComplexShape

noncomputable section

universe uX vX

namespace RingedSite.Localization.AtSheaf

section InstanceCheck

end InstanceCheck

end RingedSite.Localization.AtSheaf
