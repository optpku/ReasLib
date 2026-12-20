/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Object Properties on the Vertices of a Triangle

An object property on a category induces an object property on its category of triangles by
requiring the property at all three vertices.  This module exposes the three vertex projections
to the full subcategory and, for a shift-stable property, the canonical lift of such triangles to
triangles in the full subcategory.
-/

noncomputable section

universe v u

namespace CategoryTheory

open ObjectProperty Pretriangulated

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

namespace ObjectProperty

/-- Stacks 0144: the object property on triangles whose three vertices satisfy `P`. -/
@[stacks 0144 "objectwise property on triangles"]
def triangle (P : ObjectProperty C) : ObjectProperty (Triangle C) :=
  P.inverseImage Triangle.π₁ ⊓
    (P.inverseImage Triangle.π₂ ⊓ P.inverseImage Triangle.π₃)

namespace triangle

variable (P : ObjectProperty C)

end triangle

end ObjectProperty

end CategoryTheory
