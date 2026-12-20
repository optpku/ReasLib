/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Simplicial.Morphism
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Total topos morphisms of covariant simplicial sites

A morphism of simplicial sites `α : C' ⟶ C` in the covariant presentation induces a
continuous functor of total sites by applying `α` degreewise via `Grothendieck.map`,
and hence a morphism of topoi `h_total : Sh(C_total) ⟶ Sh(C'_total)`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

namespace CategoryTheory.SimplicialSites

variable {C C' : SimplexCategory ⥤ Cat.{v, u}}
variable (J : ∀ n, Precoverage (C.obj n)) (J' : ∀ n, Precoverage (C'.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J' n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C'.obj m)ᵒᵖ ⥤ Type w),
    ((C'.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instC : IsMorphismDiagram C J] [instC' : IsMorphismDiagram C' J']
variable (α : C' ⟶ C)
variable [∀ n (P : (C'.obj n)ᵒᵖ ⥤ Type w), ((α.app n).toFunctor).op.HasLeftKanExtension P]
variable [hα : IsMorphism J J' α]
include instC instC' hα

namespace IsMorphism

/-- The functor `v_total : C'_total ⥤ C_total` obtained by applying the component functors
of `α` in each degree. -/
def totalFunctor : totalSite C' ⥤ totalSite C :=
  (Grothendieck.map (Functor.whiskerRight α Cat.opFunctor.{v, u})).op

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J' n).toGrothendieck (Type w)]

variable [∀ P : (totalSite C')ᵒᵖ ⥤ Type w, ((totalFunctor α).op).HasLeftKanExtension P]

end IsMorphism

end CategoryTheory.SimplicialSites

