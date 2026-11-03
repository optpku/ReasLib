/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.FilteredColimits.Cardinal

/-!
# Ordinal-indexed colimits of sheaves

The core ordinal statement is formulated for a coverage.  A separate precoverage bridge retains
the source presentation without exposing its pullback and base-change construction in the core
API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.Sites.FilteredColimitSections

variable {C : Type u} [Category.{v} C] {K : Coverage C}
variable [HasWeakSheafify K.toGrothendieck (Type (max u v))]

end CategoryTheory.Sites.FilteredColimitSections

namespace CategoryTheory.Precoverage.FilteredColimitSections

variable {C : Type u} [Category.{v} C] {K : Precoverage C}
variable [K.HasPullbacks] [K.IsStableUnderBaseChange]
variable [HasWeakSheafify K.toCoverage.toGrothendieck (Type (max u v))]

end CategoryTheory.Precoverage.FilteredColimitSections
