/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.MapAdjunctions.Mapping

/-!
# Pseudofunctorial action on mapped adjunctions

The pseudofunctor assembled from the pointwise hom-category action and its computation API.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

section MapAdjunctionsAction

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): `mapAdjunctions` has explicit object, `1`-morphism, and
`2`-morphism actions. Its identity and composition comparisons specialize
`PointwiseAdjunction.mapAdj.idIso` and `.compIso`; every component therefore has explicit
identity mate data. No comparison morphism is selected through an existential witness.
The `sorryAx` in these owners comes from mate/modification coherence and the five
pseudofunctor coherence proof fields, as well as proof fields
inherited from the existing `Pseudofunctor.mapAdj` owner. -/

end MapAdjunctionsAction

end Pseudofunctor

end CategoryTheory
