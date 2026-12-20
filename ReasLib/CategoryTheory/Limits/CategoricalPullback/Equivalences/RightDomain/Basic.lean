/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell

/-!
# Right-domain maps of categorical pullbacks

Precomposition of the right cospan leg, its induced categorical-pullback map, and the canonical
property-transfer instances. Explicit inverse and equivalence data live in later leaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory
namespace Limits.CategoricalPullback

section CategoricalPullbackEquivalencesImplementation

section CatPullbackMore

variable {A₀ B₀ D₀ : Type*} [Category A₀] [Category B₀] [Category D₀]

/-- Precomposition of the right pullback leg as a categorical cospan transformation. -/
def DomainChange.Right.transform
    {B₀' : Type*} [Category B₀'] (E : B₀' ⥤ B₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
  CatCospanTransform F (E ⋙ G) F G :=
  CatCospanTransform.ofIso
    (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
    (Functor.rightUnitor (E ⋙ G))

/-- The inverse cospan transformation to right-domain change along an equivalence. Its right
square is obtained from the counit of the domain equivalence. -/
def DomainChange.Right.inverseTransform
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    CatCospanTransform F G F (E.functor ⋙ G) :=
  CatCospanTransform.ofIso
    (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
    (Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm ≪≫
      Functor.isoWhiskerRight E.counitIso.symm G ≪≫
        Functor.associator E.inverse E.functor G)

/-- Precompose the right leg with a functor `E` on its domain. -/
noncomputable def DomainChange.Right.map {B₀' : Type*} [Category B₀'] (E : B₀' ⥤ B₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) : F ⊡ (E ⋙ G) ⥤ F ⊡ G :=
  CategoricalPullback.map (DomainChange.Right.transform E F G)

/-- The explicit inverse to right-domain change along an equivalence. -/
noncomputable def DomainChange.Right.inverse
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    F ⊡ G ⥤ F ⊡ (E.functor ⋙ G) :=
  CategoricalPullback.map (DomainChange.Right.inverseTransform E F G)

namespace DomainChange.Right.map

end DomainChange.Right.map

end CatPullbackMore

end CategoricalPullbackEquivalencesImplementation
end Limits.CategoricalPullback
end CategoryTheory
