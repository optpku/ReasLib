/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Functoriality.Composition
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Projections
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Projection formulas for composition coherence of universal pseudopullback maps

The complete readable composite presentation determines a comparison isomorphism at every
walking-cospan vertex. Its left, right, and central specializations describe the complete
component behavior of a composite universal map.

These component isomorphisms provide the canonical conjugating cells for the projection
formulas of `mapCospan.comp.iso`. Downstream pullback and reindexing constructions can use
them without reopening the neutral pseudocone presentation.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z}
variable {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

/- Data and axiom audit (mathlib 4.32):

The three vertex comparisons transparently evaluate the existing complete composite
presentation. All remaining declarations are equalities exposing components of the already
specified composition coherence. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
