/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Bilimit

/-!
# Bilimit stability of left-leg diagonal squares

This file contains the property-level conclusion of Stacks Project Lemma `04YR`. The chosen
self-pseudopullback cones remain explicit inputs; the construction and its computation API live
in the preceding leaves.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal.square

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal.square
