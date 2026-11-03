/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.MappingPath
public import ReasLib.CategoryTheory.Fibered.InGroupoids

/-!
# Mapping paths in groupoids

The groupoid-fibration property of a mapping-path projection is optional
fibered-category infrastructure. It is kept separate from the ordinary
categorical mapping-path construction.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor

namespace MappingPath

variable {C : Type u₁} {D : Type u₂}
variable [Category.{v₁} C] [Category.{v₂} D]

end MappingPath

end Functor

end CategoryTheory
