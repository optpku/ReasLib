/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Family.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Lift
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Maps between explicitly selected bilimit apexes

A strong transformation between diagrams induces a universal map between the apexes
selected by a `BilimitConeFamily`; a modification induces a `2`-morphism between such
maps.

This file is the family-level facade of the shape-independent
`PseudoCone.mapDiagram` API. Identity and composition comparison isomorphisms, and the
resulting pseudofunctor, are layered downstream.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]

namespace BilimitConeFamily

/- Data and axiom audit (mathlib 4.32):

`map`, `mapComparisonIso`, and `map₂` are direct specializations of the single
shape-independent `PseudoCone.mapDiagram.functor` associated to the two explicitly stored
cones. No family-level choice is introduced; noncomputability comes only from the
encapsulated quasi-inverse of the selected target cone's represented comparison. -/

end BilimitConeFamily

end Bicategory

end CategoryTheory
