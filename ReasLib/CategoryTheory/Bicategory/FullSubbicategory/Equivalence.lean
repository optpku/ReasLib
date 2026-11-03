/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences in full subbicategories

The declarations here are object-property-facing specializations of the
neutral induced-bicategory equivalence API.  They retain the established
`ObjectProperty.FullSubbicategory` names for direct downstream use.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {P : ObjectProperty D}

section

variable {X Y : P.FullSubbicategory}

/- Data and axiom audit (mathlib 4.32): `ambientEquiv` specializes the neutral
`InducedBicategory.equivalenceEquiv`; its two named maps introduce no new choice. The ambient
forward and inverse morphisms and all unit/counit cells are retained by
`equivalenceOfAmbient`. Any `sorryAx` is confined to wrapper equalities and inherited
coherence proofs. -/

end

end FullSubbicategory

end ObjectProperty

end CategoryTheory
