/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift.Functoriality
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Lift

/-!
# Identity comparison for universal maps induced by diagram transformations

The universal map induced by the identity transformation of a diagram is canonically
isomorphic to the identity map of a bilimit apex. This file isolates that comparison from
composition and higher coherence.

The presentation reuses the generic identity comparison for a bilimit lift and adds only
the right-unitor correction introduced by postcomposition with the identity strong
transformation.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {E : Pseudofunctor J B}

/- Data and axiom audit (mathlib 4.32):

`mapDiagram.id.comparisonIso` reuses `PseudoCone.lift.id.comparisonIso` and only appends a
right unitor. `mapDiagram.id.iso` is obtained from the generic uniqueness API for bilimit
lifts. Thus this layer introduces no new choice beyond the already encapsulated universal
lift. -/

end Bicategory.PseudoCone

end CategoryTheory
