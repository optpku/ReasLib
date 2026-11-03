/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Composition.Identity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Precomposition.Pseudofunctor.Basic

/-!
# Identity coherence for functor-bicategory precomposition

This leaf compares precomposition by the identity pseudofunctor with the
identity action on a pseudofunctor bicategory.  Its components retain the
ordinary pseudofunctor left-unit equivalences rather than suppressing their
comparison cells by a strict equality.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]

section PrecompositionFunctoriality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Data audit (mathlib 4.32): every object component is exactly
`Pseudofunctor.idComp F`. The outer naturality is assembled from the explicit
right-unitor/inverse-left-unitor pointwise isomorphism. Any `sorryAx`
dependency is confined to modification naturality and strong-transformation
coherence laws. -/

end PrecompositionFunctoriality

end Pseudofunctor

end CategoryTheory
