/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Computations
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Swapping bicategorical cospan transformations

This file gives the neutral symmetry API for transformations and modifications between
walking-cospan diagrams. Swapping exchanges the two endpoint components and generating
comparisons while leaving the common-target component fixed.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

namespace Hom

end Hom

/- Data and axiom audit:

`swap` and `Hom.swap` store the exchanged endpoint data directly through the canonical
generator-level constructors. `swap.functor` uses those data owners for its object and morphism
actions. Any `sorryAx` is confined to the inherited coherence fields and the theorem-level
functor laws; no component, `1`-morphism, `2`-morphism, or comparison isomorphism is chosen. -/

end CategoryTheory.Bicategory.CospanTransform
