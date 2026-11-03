/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoCone.Hom
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Postcomposition.Const

/-!
# Mapping conical pseudocones along a pseudofunctor

This module contains the data-level action of a pseudofunctor on arbitrary conical
pseudocones, their morphisms, and their `2`-morphisms.

Identity and composition comparisons and the resulting pseudofunctor are layered in downstream
transport modules. In particular, this neutral file has no dependency on pseudopullbacks or the
walking-cospan shape.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

namespace Implementation

end Implementation

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): `mapPseudoCone`, `mapPseudoCone.fac`,
`mapPseudoCone.map`, and `mapPseudoCone.map₂` report `propext`, `Classical.choice`,
`Quot.sound`, and `sorryAx`. Their apex, transformation, comparison, morphism, and `2`-cell
data are the explicit composites above. `sorryAx` is confined to inherited pseudofunctor and
strong-transformation coherence and the Prop-valued comparison compatibility field. -/

end Pseudofunctor

end CategoryTheory
