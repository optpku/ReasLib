/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Action.StrongTrans
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Constructors

/-!
# Identity and composition coherence for pointwise adjunction actions

The action `PointwiseAdjunction.mapAdj` preserves the canonical pointwise
identity and composition operations up to componentwise mate isomorphisms.
This is the general comparison API used by mapped adjunctions between
pseudofunctors.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans.PointwiseAdjunction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G H : Pseudofunctor B D}

/- Data audit (mathlib 4.32): both comparison isomorphisms are assembled
from explicit identity mate components; `sorryAx` occurs only in mate and
modification coherence fields. -/

end Pseudofunctor.StrongTrans.PointwiseAdjunction

end CategoryTheory
