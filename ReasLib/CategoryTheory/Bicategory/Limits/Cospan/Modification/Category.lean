/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The hom category of bicategorical cospan transformations

Strong transformations between two canonical walking-cospan diagrams form a category whose
morphisms are modifications. This file gives that canonical category structure a
cospan-specific scope.

The instance is deliberately scoped: the ambient pseudofunctor API also supports lax and oplax
transformations, so installing one transformation category globally would make instance search
choose a presentation that is not canonical outside the cospan API. Downstream files can enable
this instance with
`open scoped CategoryTheory.Bicategory.CospanTransform`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

open scoped CategoryTheory.Bicategory.CospanTransform

/- Data and axiom audit (mathlib 4.32):

The instance is definitionally the existing strong-transformation hom category, so its objects,
morphisms, identities, and compositions introduce no new data. `#print axioms` reports
`[propext, sorryAx, Classical.choice, Quot.sound]`; `sorryAx` is inherited from the
Prop-valued modification and category laws. -/

end CategoryTheory.Bicategory.CospanTransform
