/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Presentation
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Computations.Construction

/-!
# Computations for left-leg diagonal squares

This file exposes the construction at the levels used by downstream calculations: cospan
components, relative-diagonal projections, the two complete cone presentations, the resulting
uniqueness cells, and the fields of the final readable square.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

noncomputable section

/-!
# Presentation computations for left-leg diagonal squares

Vertex components and comparison formulas for the presentation layer.
-/

end

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal
