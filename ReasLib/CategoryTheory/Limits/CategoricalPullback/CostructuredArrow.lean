/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Costructured arrows of a composite as a categorical pullback

The reverse comparison composes the supplied structural isomorphism with the
supplied costructured arrow. Its objects, maps and unit/counit use only these
given data, with no chosen preimages or abstract equivalence certificate.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Limits.CategoricalPullback

universe uA vA uC vC uD vD

namespace CategoryTheory.Limits.CategoricalPullback.CostructuredArrow

variable {A : Type uA} [Category.{vA} A]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (F : A ⥤ C) (G : C ⥤ D) (d : D)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The precomposition square on the two costructured-arrow projections. -/
def square : CatCommSqOver F (CategoryTheory.CostructuredArrow.proj G d)
    (CategoryTheory.CostructuredArrow (F ⋙ G) d) where
  fst := CategoryTheory.CostructuredArrow.proj (F ⋙ G) d
  snd := CategoryTheory.CostructuredArrow.pre F G d
  iso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro x y f
    change F.map f.left ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.left
    simp)

end CategoryTheory.Limits.CategoricalPullback.CostructuredArrow
