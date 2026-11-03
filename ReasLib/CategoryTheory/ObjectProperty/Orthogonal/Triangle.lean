/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Orthogonals and Morphisms in Distinguished Triangles

For a shift-stable object property, orthogonality of an outer object in a distinguished triangle
is equivalent to the corresponding Bousfield local or colocal condition on the adjacent map.
The two directions are exposed symmetrically under the right- and left-orthogonal owners.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe v u

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace RightOrthogonal

end RightOrthogonal

namespace LeftOrthogonal

end LeftOrthogonal

end CategoryTheory.ObjectProperty
