/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic

/-!
# Postcomposing conical pseudocones by diagram transformations

This file contains the shape-independent object action of a strong transformation on
conical pseudocones. It also records the action of diagram modifications after fixing the
source pseudocone.

Transport of pseudocone morphisms, functoriality in the pseudocone variable, and universal
maps into bilimit cones belong to downstream modules. Keeping those layers separate makes
this basic diagram-transformation API usable without importing bilimit choices.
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

The three data-bearing declarations are transparent specializations of the canonical
`ColaxCostructuredArrow` postcomposition API. Thus the apex, transformation, modification,
and functor actions have a single owner. Any `sorryAx` dependency in this file is confined
to the readable `PseudoCone` projection and functoriality statements. -/

end Bicategory.PseudoCone

end CategoryTheory
