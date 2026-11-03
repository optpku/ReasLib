/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strong transformations from locally induced pseudofunctor lifts

An ambient strong transformation from a pseudofunctor `G` to the canonical inclusion of an
already locally induced pseudofunctor `H` lifts to a strong transformation from
`LocallyInducedBicategory.liftPseudofunctor G` directly to `H`. This is the pseudofunctorial
counterpart of the strict identity-target construction and avoids rebuilding target comparison
data in applications.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe w v u uB wA vA uA

namespace CategoryTheory.Bicategory.LocallyInducedBicategory

open CategoryTheory ObjectProperty
open scoped CategoryTheory.Bicategory

variable {B : Type uB}
variable {D : Type u} [Bicategory.{w, v} D]
variable {F : B → D} {Q : HomProperty F} [Q.IsMultiplicative]
variable {A : Type uA} [Bicategory.{wA, vA} A]

namespace StrongTrans

namespace Implementation.LiftTo

variable (G : Pseudofunctor A (InducedBicategory D F))
variable (map_mem : ∀ {X Y : A} (f : X ⟶ Y),
  Q (G.obj X) (G.obj Y) (G.map f).hom)

end Implementation.LiftTo

end StrongTrans

end CategoryTheory.Bicategory.LocallyInducedBicategory
