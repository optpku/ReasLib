/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Local object properties on a precoverage

This module re-exports `CategoryTheory.ObjectProperty.IsLocal`. An object property is local
for a precoverage if it is invariant under isomorphism and, for each covering presieve of an
object, holds on that object exactly when it holds on all domains of the covering arrows.
The exports include equivalent criteria using zero hypercovers and closure under binary
infima of object properties.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty.IsLocal

variable {C : Type u} [Category.{v} C]

end CategoryTheory.ObjectProperty.IsLocal
