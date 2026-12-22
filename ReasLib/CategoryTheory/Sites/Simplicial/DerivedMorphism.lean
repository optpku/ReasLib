/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Simplicial.TotalMorphism
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Derived mixed identity for a morphism of simplicial sites

A morphism of simplicial sites `α : C' ⟶ C` in the covariant presentation induces
abelian direct images `h_total,*` and `h_n,*`. Restriction along `g_n` commutes with
unbounded derived direct image: `(g'_n)⁻¹ ∘ R h_total,* ≅ R h_n,* ∘ g_n⁻¹` on
`D(Ab(C_total))`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open ComplexShape
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

namespace CategoryTheory.SimplicialSites

section Restriction

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

variable [∀ n, HasDerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})]

end Restriction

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

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J' n).toGrothendieck (Type w)]

variable [∀ P : (totalSite C')ᵒᵖ ⥤ Type w, ((IsMorphism.totalFunctor α).op).HasLeftKanExtension P]

variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J' n).toGrothendieck AddCommGrpCat.{w}]

variable [∀ n, HasDerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w})]

variable [∀ n, IsGrothendieckAbelian.{max u v}
    (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})]

namespace IsMorphism

/-- The abelian direct image `h_n,*` of the degree-`n` morphism of topoi. -/
abbrev pushforwardAb (n : SimplexCategory) :
    Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w} ⥤
      Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w} :=
  (α.app n).toFunctor.sheafPushforwardContinuous AddCommGrpCat.{w}
    (J' n).toGrothendieck (J n).toGrothendieck

end IsMorphism

end CategoryTheory.SimplicialSites
