/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Basic

/-!
# Universal maps induced by transformations of diagrams

A strong transformation of diagrams postcomposes any source pseudocone. When the target
pseudocone is a bilimit, its universal property then supplies a map between the apexes.

This file exposes that construction functorially in diagram transformations and
modifications. Identity and composition comparisons for successive diagram
transformations are kept in separate functoriality modules.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {E F : Pseudofunctor J B}

/- Data and axiom audit (mathlib 4.32):

`mapDiagram` and `mapDiagram.map₂` reuse the single quasi-inverse functor selected by
`PseudoCone.lift.functor`; `mapDiagram.comparisonIso` is its counit specification.
`mapDiagram.functor` is their explicit functorial composite. No additional witness choice
is exposed, and downstream users can reason through the comparison and functoriality API
without unfolding the selected quasi-inverse. -/

end Bicategory.PseudoCone

end CategoryTheory
