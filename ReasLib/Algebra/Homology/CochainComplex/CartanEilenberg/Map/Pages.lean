/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Functor
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Pages

/-!
# Initial-page maps of Cartan--Eilenberg resolutions

A map of mapped Cartan--Eilenberg double complexes induces maps on both page-one complexes and
their page-two homology objects.  Derived-functor comparisons are kept in the separate
`CartanEilenberg.Map.DerivedPages` leaf.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [CategoryWithHomology B]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

namespace First

/-- The induced map on the first page-one complex in vertical homology degree `q`. -/
@[stacks 015J "first Cartan-Eilenberg page-one map"]
noncomputable abbrev pageOne
    (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    HomologicalComplex₂.First.PageOne.complex (I.mapBicomplex F) q ⟶
      HomologicalComplex₂.First.PageOne.complex (J.mapBicomplex F) q :=
  ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
    (mapped f F)

/-- The induced map on a first page-two entry. -/
@[stacks 015J "first Cartan-Eilenberg page-two map"]
noncomputable abbrev pageTwo
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    HomologicalComplex₂.First.PageTwo.entry (I.mapBicomplex F) p q ⟶
      HomologicalComplex₂.First.PageTwo.entry (J.mapBicomplex F) p q :=
  HomologicalComplex.homologyMap (pageOne f F q) p

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution.Map
