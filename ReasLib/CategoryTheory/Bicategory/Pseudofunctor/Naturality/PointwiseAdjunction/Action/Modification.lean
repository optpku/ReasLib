/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Action.StrongTrans

/-!
# Modification action of pointwise adjunctions

This leaf maps modifications and functor-bicategory `2`-morphisms through the
canonical conjugate-mate construction used by pointwise adjunction actions.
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

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Data audit (mathlib 4.32): `mapAdj.modification.component` uses
`Bicategory.conjugateEquiv` for its explicit right-adjoint component.
`mapAdj.mapIso` retains both mapped directions explicitly. Any `sorryAx` is
confined to modification naturality, functoriality, and inverse laws. -/

end PointwiseAdjunction

end Pseudofunctor.StrongTrans

end CategoryTheory
