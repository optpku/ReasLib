/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Family.Map
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Functoriality.Composition
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Composition comparison for a family of selected bilimit apexes

For an explicit `BilimitConeFamily`, universal maps induced by successive diagram
transformations compose canonically to the map induced by their composite.

The family-facing comparison is oriented as
`map (α ≫ β) ≅ map α ≫ map β`, matching the `mapComp` field of a pseudofunctor.
The complete represented-cone presentation and its two projection formulas are retained
for downstream coherence arguments.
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

`mapCompComparisonIso` directly specializes the shape-independent composite presentation,
and `mapCompIso` only reverses its universal-lift orientation for the pseudofunctor API.
No family-level composition map, comparison cell, or witness is independently chosen. -/

end BilimitConeFamily

end Bicategory

end CategoryTheory
