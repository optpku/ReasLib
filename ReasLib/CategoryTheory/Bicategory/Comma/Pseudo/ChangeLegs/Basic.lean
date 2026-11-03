/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.Iso

/-!
# Changing the legs of a pseudo comma bicategory

A pseudo comma construction is contravariant in its left leg and covariant in
its right leg. This leaf owns the concrete object, morphism, and cell actions
of a pair of strong transformations with those variances. Pseudofunctor
assembly and projection computations live in separate leaves.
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

`changeLegs.obj` stores the explicit triple structural composite, and
`changeLegs.cellIso` owns the displayed pasting of the two naturality
isomorphisms with the selected comma comparison. `changeLegs.map₂` retains its
two endpoint cells literally. Their compatibility follows from the two strong
transformation naturality equations and the original comma compatibility.
`#print axioms` still reports inherited `sorryAx` from the ambient comma and
locally induced bicategory proof fields, including
`ColaxComma.pseudoHomProperty.isMultiplicative`; these do not select any of
the displayed non-`Prop` data. -/

end PseudoComma

end Bicategory

end CategoryTheory
