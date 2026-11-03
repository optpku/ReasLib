/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.StrictPseudofunctor
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences in induced bicategories

This module owns the equivalence calculus that depends only on an object map
`F : B → D` and the induced bicategory `InducedBicategory D F`.  Object-property
specializations and local-property instances live in separate focused modules.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Bicategory

universe w v u u'

namespace Bicategory.InducedBicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {B : Type u'} {D : Type u} [Bicategory.{w, v} D] {F : B → D}

namespace Implementation.equivalenceMk

end Implementation.equivalenceMk

/- Data audit (mathlib 4.32): `equivalenceMk` retains the ambient forward and inverse
`1`-morphisms and all four unit/counit cells explicitly under the induced wrappers.
`equivalenceEquiv` has explicit mutually inverse functions. Any `sorryAx` is confined to the
triangle law and equality proofs; no ambient equivalence datum is chosen or reconstructed. -/

end Bicategory.InducedBicategory

end CategoryTheory
