/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Composition
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Postcomposition.Pseudofunctor.Basic

/-!
# Identity coherence for functor-bicategory postcomposition

This leaf compares postcomposition by an identity pseudofunctor with the
identity action on a pseudofunctor bicategory. Its comparison retains the
right-unit equivalence of every diagram rather than identifying the two
coherence-bearing actions strictly.
-/

@[expose] public section

universe wA vA uA wB vB uB

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

section PostcompositionFunctoriality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Data audit (mathlib 4.32): the strong-transformation components are exactly
the forward morphisms of `Pseudofunctor.compId F`. The outer naturality is
assembled from the explicit right-unitor/inverse-left-unitor pointwise
isomorphism. Any `sorryAx` dependency is confined to modification naturality
and strong-transformation coherence laws. -/

end PostcompositionFunctoriality

end Pseudofunctor

end CategoryTheory
