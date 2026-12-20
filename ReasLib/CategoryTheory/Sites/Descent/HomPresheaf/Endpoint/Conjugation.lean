/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Endpoint isomorphisms for canonical Hom-presheaves

This module packages conjugation by isomorphisms of the source and target
fiber objects. Its interaction with endpoint actions and the endpoint functor
is recorded separately in `Endpoint.Functoriality`.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]

/-- Objectwise endpoint conjugation on a canonical Hom-presheaf. -/
def PresheafHom.Congr.appEquiv
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} {x₁ x₂ y₁ y₂ : F.obj (.mk (op U))}
    (ex : x₁ ≅ x₂) (ey : y₁ ≅ y₂) (W : (Over U)ᵒᵖ) :
    (F.presheafHom x₁ y₁).obj W ≃ (F.presheafHom x₂ y₂).obj W :=
  Iso.homCongr
    ((F.map W.unop.hom.op.toLoc).toFunctor.mapIso ex)
    ((F.map W.unop.hom.op.toLoc).toFunctor.mapIso ey)

end Pseudofunctor

end CategoryTheory
