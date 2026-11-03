/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.ChangeLegs.Computations
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Precomposition.StrongTrans

/-!
# Changing the common target pseudofunctor of a pseudo comma bicategory

A change of common target diagram requires an equivalence, rather than merely
a strong transformation: the left pseudo comma leg is contravariant while the
right leg is covariant. This leaf specializes `PseudoComma.changeLegs` to that
frequent situation.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe wA vA uA wB vB uB wC vC uC wD vD uD

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

namespace PseudoComma

variable {H K : C ⥤ᵖ D}

end PseudoComma

end Bicategory

end CategoryTheory
