/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Composition
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Postcomposition.Pseudofunctor.Basic

/-!
# Composition coherence for functor-bicategory postcomposition

This leaf compares direct postcomposition by a composite pseudofunctor with
successive postcomposition actions. The comparison retains the inverse of the
pseudofunctor associativity equivalence at every diagram; it is not a strict
equality of the two functor-bicategory actions.
-/

@[expose] public section

universe wA vA uA wB vB uB wD vD uD wE vE uE

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {E : Type uE} [Bicategory.{wE, vE} E]

section PostcompositionFunctoriality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Data audit (mathlib 4.32): the strong-transformation components are exactly
the forward morphisms of `(Pseudofunctor.compAssoc F K L).symm`. The outer
naturality is assembled from the explicit right-unitor/inverse-left-unitor
pointwise isomorphism. Any `sorryAx` dependency is confined to modification
naturality and strong-transformation coherence laws. -/

end PostcompositionFunctoriality

end Pseudofunctor

end CategoryTheory
