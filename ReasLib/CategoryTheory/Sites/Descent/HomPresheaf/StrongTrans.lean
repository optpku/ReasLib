/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Endpoint.Conjugation

/-!
# Strong-transformation action on canonical Hom-presheaves

A pseudonatural transformation between `Cat`-valued pseudofunctors acts on
every canonical Hom-presheaf by conjugating with its naturality isomorphism.
This file owns the pointwise map, its endpoint naturality, and compatibility
with modifications.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]

namespace StrongTrans

variable {P Q R : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP}}

/-- The map on one value of a Hom-presheaf induced by a strong transformation. It conjugates
the image of a morphism by the pseudonaturality isomorphism. -/
def presheafHomMapApp
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) (W : (Over U)ᵒᵖ) :
    (P.presheafHom x y).obj W ⟶
      (Q.presheafHom
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y)).obj W :=
  ↾fun δ ↦
    (η.naturality W.unop.hom.op.toLoc).inv.toNatTrans.app x ≫
      (η.app (LocallyDiscrete.mk (op W.unop.left))).toFunctor.map δ ≫
        (η.naturality W.unop.hom.op.toLoc).hom.toNatTrans.app y

end StrongTrans

end Pseudofunctor

end CategoryTheory
