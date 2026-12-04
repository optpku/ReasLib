/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Locality of morphism properties on a site

This module reexports Mathlib's definitions and criteria for locality with respect to a
precoverage. A property local at the source can be checked after precomposing with the maps
in a cover of the source. A property local at the target can be checked on the pullbacks
along the maps in a cover of the target, when those pullbacks exist. The reexport includes
formulations of both criteria using zero hypercovers.
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty.IsLocalAtSource

variable {C : Type u} [Category.{v} C]

end CategoryTheory.MorphismProperty.IsLocalAtSource

namespace CategoryTheory.MorphismProperty.IsLocalAtTarget

variable {C : Type u} [Category.{v} C]

end CategoryTheory.MorphismProperty.IsLocalAtTarget
