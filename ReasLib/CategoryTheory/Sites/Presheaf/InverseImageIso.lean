/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage

/-!
# Natural isomorphisms acting on presheaf inverse image

Opposite whiskering sends a natural isomorphism of covariant functors to a
contravariant isomorphism of their presheaf inverse-image functors.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v u' v' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

/-- The isomorphism of `A`-valued presheaf inverse images induced by a natural
isomorphism of covariant functors. If `e : F ≅ G`, then this is
`presheafInverseImage G A ≅ presheafInverseImage F A`. -/
def presheafInverseImageIso {F G : C ⥤ D} (e : F ≅ G) (A : Type w) [Category A] :
    presheafInverseImage G A ≅ presheafInverseImage F A :=
  (whiskeringLeft Cᵒᵖ Dᵒᵖ A).mapIso (NatIso.op e)

end CategoryTheory.Functor
