/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Diagram
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pretriangulated.TriangleMorphism.Pro
public import ReasLib.CategoryTheory.Pro.Value
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Essential constancy in sequential systems of distinguished triangles

In a sequential system of distinguished triangles, essential constancy of the outer vertex
systems produces a distinguished triangle of values and forces essential constancy of the middle
vertex system.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open CategoryTheory.Pretriangulated
open scoped CategoryTheory ZeroObject

universe u v

namespace CategoryTheory.Pro.Sequential.Distinguished.EssentiallyConstant

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

end CategoryTheory.Pro.Sequential.Distinguished.EssentiallyConstant
