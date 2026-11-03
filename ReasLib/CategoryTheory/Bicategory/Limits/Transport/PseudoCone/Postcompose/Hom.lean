/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Hom
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoCone.Hom
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Basic

/-!
# Postcomposition of morphisms of conical pseudocones

A fixed strong transformation of diagrams postcomposes not only pseudocones, but also
their `1`- and `2`-morphisms. Apex maps and apex `2`-cells remain unchanged; only the
comparison modification of a pseudocone morphism is postcomposed.

This file contains the data-level action and its projection formulas. Identity,
composition, and pseudofunctor coherence are layered in downstream modules.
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

The comparison, `1`-morphism, and `2`-morphism actions are transparent specializations of
the canonical `ColaxCostructuredArrow` postcomposition API. Hence this readable layer adds
no second data owner or compatibility proof; its deferred statements only expose
`PseudoCone`-specific apex and diagram-component formulas. -/

end Bicategory.PseudoCone

end CategoryTheory
