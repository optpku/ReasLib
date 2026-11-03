/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Bifiltered.Morphism
public import ReasLib.CategoryTheory.Filtration.Category

@[expose] public section

/-!
# The category of bifiltered objects

Bifiltered objects form a category. Forgetting either filtration is functorial, and both
filtered views have the same underlying morphism.
-/

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.BifilteredObject

variable {C : Type u} [Category.{v} C]

end CategoryTheory.BifilteredObject
