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
# Left-domain maps of categorical pullbacks

Precomposition of the left cospan leg, its induced categorical-pullback map, and the canonical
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

/-- Precomposition of the left pullback leg as a categorical cospan transformation. -/
def DomainChange.Left.transform
    {A₀' : Type*} [Category A₀'] (E : A₀' ⥤ A₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    CatCospanTransform (E ⋙ F) G F G :=
  CatCospanTransform.ofIso
    (Functor.rightUnitor (E ⋙ F))
    (Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)

/-- The inverse cospan transformation to left-domain change along an equivalence. Its left square
is obtained from the counit of the domain equivalence. -/
def DomainChange.Left.inverseTransform
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    CatCospanTransform F G (E.functor ⋙ F) G :=
  CatCospanTransform.ofIso
    (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm ≪≫
      Functor.isoWhiskerRight E.counitIso.symm F ≪≫
        Functor.associator E.inverse E.functor F)
    (Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)

/-- Precompose the left leg with a functor `E` on its domain. -/
noncomputable def DomainChange.Left.map {A₀' : Type*} [Category A₀'] (E : A₀' ⥤ A₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) : (E ⋙ F) ⊡ G ⥤ F ⊡ G :=
  CategoricalPullback.map (DomainChange.Left.transform E F G)

/-- The explicit inverse to left-domain change along an equivalence. -/
noncomputable def DomainChange.Left.inverse
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀)
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    F ⊡ G ⥤ (E.functor ⋙ F) ⊡ G :=
  CategoricalPullback.map (DomainChange.Left.inverseTransform E F G)

namespace DomainChange.Left.map

end DomainChange.Left.map

end CatPullbackMore

end CategoricalPullbackEquivalencesImplementation
end Limits.CategoricalPullback
end CategoryTheory
