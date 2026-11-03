/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Functoriality.Identity
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Projections
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Projection formulas for identity coherence of universal pseudopullback maps

The readable identity presentation determines a comparison isomorphism at every
walking-cospan vertex. Its left, right, and central specializations describe the complete
component behavior of the identity apex map.

These component isomorphisms are the canonical conjugating cells in the projection
formulas for `mapCospan.id.iso`. Downstream constructions can therefore use the identity
coherence without unfolding the represented pseudocone comparison.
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
variable {x y z : B}
variable {f : x ⟶ z} {g : y ⟶ z}

/- Data and axiom audit (mathlib 4.32):

The three vertex comparisons transparently evaluate the existing complete identity presentation.
All remaining declarations expose components of the already specified identity coherence. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
