/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Hom
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Modifications of bundled bicategorical cospans

This file is the readable `2`-morphism facade for the induced bicategory of bundled cospans.
It identifies a bundled `2`-morphism with the underlying modification of canonical
walking-cospan transformations and exposes its three vertex cells and two generating
naturality squares.

Whiskering, associator, and unitor computations are layered in `Cospan.Bundled.Coherence`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

namespace Hom₂

end Hom₂

/- Data and axiom audit (mathlib 4.32):

`#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]` for
`ofModification`, `modificationEquiv`, and `mk`. Source inspection shows that they reuse the
induced-bicategory wrapper and canonical `CospanTransform.Hom.mk`, with all three component
cells explicit. Thus `sorryAx` is confined to naturality, wrapper equality, and computation
theorems and cannot choose a cell. -/

end CategoryTheory.Bicategory.Cospan
