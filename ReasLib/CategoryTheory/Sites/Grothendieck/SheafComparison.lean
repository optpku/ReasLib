/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.Adjunction.KanExtension
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Simplicial.SheafSystem
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTopos

/-!
# Sheaves on the total site of a fiberwise simplicial site

Comparison functors between `Sh(Grothendieck F)` and the category of sheaf systems attached
to the morphisms of topoi `f_φ` of a cocontinuous simplex diagram of sites.
-/

-- The public isomorphisms use private component maps without adding public component API.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [h_fiberwise : IsFiberwiseSite F J]
include h_fiberwise

/-- The total-category arrow `(φ, 𝟙) : V ⟶ u_φ(V)` along which `F(φ)` is restriction. -/
def stageHom {m n : SimplexCategory} (φ : m ⟶ n) (V : F.obj (op n)) :
    (ι F (op n)).obj V ⟶ (ι F (op m)).obj ((F.map φ.op).toFunctor.obj V) :=
  Hom.mk φ.op (𝟙 ((F.map φ.op).toFunctor.obj V))

end CategoryTheory.Grothendieck
