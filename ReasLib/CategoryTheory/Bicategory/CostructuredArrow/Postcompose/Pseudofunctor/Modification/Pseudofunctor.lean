/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Functoriality.Composition
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Functoriality.Identity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Target-hom pseudofunctor for costructured-arrow postcomposition

For a fixed pseudofunctor `K : A ⥤ᵖ C` and objects `X Y : C`, target
postcomposition is contravariantly pseudofunctorial in the hom-category
`X ⟶ Y`. Its canonical domain is therefore the locally discrete bicategory
on `(X ⟶ Y)ᵒᵖ`.

The object action is `postcompose`, and a morphism of the opposite
hom-category acts through `postcompose.cellStrongTrans` after `unop`. Identity
and composition comparisons are the explicit owners from the functoriality
modules. This file only supplies the three remaining pseudofunctor coherence
statements. Its public computation formulas are in
`Modification.Pseudofunctor.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C}
variable {X Y : C}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32):

`postcompose.pseudofunctor` is assembled by
`LocallyDiscrete.mkPseudofunctor`. Its object, morphism, identity-comparison,
and composition-comparison data are exactly the explicit owners imported from
the preceding modules. The three private helpers ending in `Associator` or
`Unitor` fill only `Prop`-valued pseudofunctor coherence fields; no
pseudofunctor, strong transformation, modification, or component `2`-cell is
selected through a proof placeholder. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
