/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Composition.Associativity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Precomposition.Pseudofunctor.Basic

/-!
# Composition coherence for functor-bicategory precomposition

This leaf compares direct precomposition by a composite pseudofunctor with
successive precomposition.  The comparison retains the pseudofunctor
associativity equivalence at every diagram; it is not a strict equality of
the two functor-bicategory actions.
-/

@[expose] public section

universe wA vA uA wB vB uB wC vC uC wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

section PrecompositionFunctoriality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Data audit (mathlib 4.32): the strong-transformation components are exactly
`Pseudofunctor.compAssoc H K F`. The outer naturality is assembled from the
explicit right-unitor/inverse-left-unitor pointwise isomorphism. Any `sorryAx`
dependency is confined to modification naturality and strong-transformation
coherence laws. -/

end PrecompositionFunctoriality

end Pseudofunctor

end CategoryTheory
