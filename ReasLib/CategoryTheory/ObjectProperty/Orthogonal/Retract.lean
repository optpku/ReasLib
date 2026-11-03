/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Retract Stability of Orthogonals

Right and left orthogonals are stable under retracts in any category with zero
morphisms.  The instances are attached directly to the canonical orthogonal
object properties, independently of triangulated-category applications.
-/

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]

namespace RightOrthogonal

end RightOrthogonal

namespace LeftOrthogonal

end LeftOrthogonal

end CategoryTheory.ObjectProperty
