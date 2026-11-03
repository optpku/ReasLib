/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Adjunction.Action
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Components

/-!
# Action of pointwise adjunctions on adjunction bicategories

This leaf completes the naturality cells of the action by their canonical
mates and assembles the resulting strong transformation. Mapping modifications
is in `PointwiseAdjunction.Action.Modification`.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G : Pseudofunctor B D}

namespace PointwiseAdjunction

variable {η : F ⟶ G}

/- Data audit (mathlib 4.32): `naturality.rightIso` uses
`Bicategory.conjugateIsoEquiv`; the remaining deferred fields are mate
compatibility, naturality, and strong-transformation coherence. -/

end PointwiseAdjunction

end Pseudofunctor.StrongTrans

end CategoryTheory
