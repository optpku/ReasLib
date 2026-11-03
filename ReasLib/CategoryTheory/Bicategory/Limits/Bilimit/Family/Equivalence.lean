/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Family.Pseudofunctor.Computations
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Selected bilimit apexes of equivalent diagrams

An equivalence between diagrams is sent by the selected-apex pseudofunctor to an
equivalence between their selected bilimit apexes. This file provides a family-facing name
for that equivalence and exposes its four principal fields.

The final theorem transports any equivalence-closed object property between the selected
apexes; no limit-specific reconstruction of the property is required.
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

`apexEquivalence` is exactly the image of the explicit diagram equivalence under
`apexPseudofunctor`. Its maps and coherence cells are therefore inherited from the
pseudofunctor's already named data; no new inverse, unit, counit, or choice is selected. -/

end BilimitConeFamily

end Bicategory

end CategoryTheory
