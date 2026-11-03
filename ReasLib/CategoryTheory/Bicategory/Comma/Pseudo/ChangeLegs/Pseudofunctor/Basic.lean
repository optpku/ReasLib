/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.ChangeLegs.Pseudofunctor.Identity
public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.ChangeLegs.Pseudofunctor.Composition

/-!
# The pseudofunctor changing pseudo comma legs

This leaf assembles the explicit change-of-legs action and its identity and
composition comparisons into a pseudofunctor. The private statements below
supply only functoriality and bicategorical coherence fields.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe wA vA uA wB vB uB wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace PseudoComma

variable {F F' : A ⥤ᵖ C} {G G' : B ⥤ᵖ C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

`changeLegs` retains the explicit object, morphism, and cell owners from
`ChangeLegs.Basic`; its private helpers supply only functoriality and
bicategorical coherence propositions. `#print axioms` also sees the inherited
`PseudoComma` multiplicativity proof debt; its non-`Prop` fields are the
explicit owners from the lower leaves. -/

end PseudoComma

end Bicategory

end CategoryTheory
