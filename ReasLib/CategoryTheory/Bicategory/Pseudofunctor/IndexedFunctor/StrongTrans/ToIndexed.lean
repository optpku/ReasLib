/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# From strong transformations to indexed functors

This leaf converts a strong transformation between `Cat`-valued pseudofunctors on a locally
discrete opposite into the universe-polymorphic indexed-functor owner.
-/

@[expose] public section

universe uC vC uF vF

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}

/-- The indexed naturality isomorphism obtained from a strong transformation on
`LocallyDiscrete Cᵒᵖ`. -/
def toIndexedFunctorNaturality
    (eta : StrongTrans F G) {U V : C} (f : V ⟶ U) :
    (F.map f.op.toLoc).toFunctor ⋙
        (eta.app (.mk (op V))).toFunctor ≅
      (eta.app (.mk (op U))).toFunctor ⋙
        (G.map ((𝟭 C).map f).op.toLoc).toFunctor :=
  Cat.Hom.toNatIso (eta.naturality f.op.toLoc)

end Pseudofunctor.StrongTrans

end CategoryTheory
