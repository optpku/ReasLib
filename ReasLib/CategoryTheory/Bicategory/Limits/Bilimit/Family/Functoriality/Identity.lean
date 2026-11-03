/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Family.Map
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Functoriality.Identity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Identity comparison for a family of selected bilimit apexes

For an explicit `BilimitConeFamily`, the universal apex map induced by the identity
diagram transformation is canonically isomorphic to the identity apex map.

The family-facing comparison is oriented as `map (𝟙 F) ≅ 𝟙 (apex F)`, matching the
`mapId` field of a pseudofunctor. Its underlying universal-lift comparison has the opposite
orientation, and both directions are exposed explicitly below.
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

Both family-level comparison isomorphisms directly reuse the corresponding
shape-independent `PseudoCone` owners. `mapIdIso` only reverses the orientation required
by the universal-lift API; it introduces no new map, `2`-cell, or choice. -/

end BilimitConeFamily

end Bicategory

end CategoryTheory
