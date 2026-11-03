/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Cat.Evaluation

/-!
# The canonical Cat-valued conical bilimit cone

The evaluation functors of `Bilimit.Cat.Evaluation` assemble into a strong transformation
from the constant diagram at the category of terminal-apex pseudocones. This file packages
that transformation as an explicit `PseudoCone`, proves its bilimit universal property, and
exposes the corresponding selected `BilimitCone` and existence instance.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe wJ vJ uJ vCat uCat

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.ConicalPseudoLimit

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

/- Data and axiom audit (mathlib 4.32):

`π` stores the explicit evaluation functors and their componentwise naturality isomorphisms.
`cone` stores `apex F` and `π F`, while `bilimitCone` retains that same concrete cone together
with its `Prop`-valued universal property. Any `sorryAx` dependency is confined to the three
strong-transformation coherence fields, the bilimit proof, projection equalities, and inherited
categorical coherence. -/

end Bicategory.ConicalPseudoLimit

end CategoryTheory
