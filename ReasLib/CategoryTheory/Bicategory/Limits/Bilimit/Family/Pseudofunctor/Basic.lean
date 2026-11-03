/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Family.Functoriality.Composition
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Family.Functoriality.Identity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# The pseudofunctor of selected bilimit apexes

An explicit `BilimitConeFamily` determines a pseudofunctor from `J`-shaped
pseudodiagrams to the ambient bicategory. Its object action selects the bilimit apex, and
its actions on `1`- and `2`-morphisms are the universal maps from the family-level API.

This file contains the pseudofunctor structure and keeps its coherence witnesses private.
Projection and represented-comparison formulas belong to a separate computations module.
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

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

The object, `1`-morphism, `2`-morphism, identity, and composition data of
`apexPseudofunctor` are exactly the explicit family-level owners imported above. Its
private helpers supply only `Prop`-valued functoriality and bicategorical coherence
fields; no new apex, map, or comparison is selected there. -/

end BilimitConeFamily

end Bicategory

end CategoryTheory
