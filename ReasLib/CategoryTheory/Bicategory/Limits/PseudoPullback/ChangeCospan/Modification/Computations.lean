/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Modification.Construction

/-!
# Computations for modifications acting on readable changed-cospan cones

This leaf contains the vertexwise component formulas for the explicit
`changeCospan.modification` action. Identity and vertical-composition laws are kept in
`Modification.Functoriality` so ordinary-functor construction does not load these readouts.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- The declarations in this leaf are proposition-valued readouts and introduce no additional
modification data. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
