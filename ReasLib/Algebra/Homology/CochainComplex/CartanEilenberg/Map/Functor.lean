/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Functoriality
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views

/-!
# Applying a functor to a map of Cartan--Eilenberg resolutions

This leaf exposes the single mapped double-complex morphism reused by total and initial-page
constructions.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

/-- The double-complex map obtained by applying an additive functor termwise. -/
@[stacks 015J "mapped Cartan-Eilenberg resolution map"]
noncomputable abbrev mapped (f : Map I J) (F : A ⥤ B) [F.Additive] :
    I.mapBicomplex F ⟶ J.mapBicomplex F :=
  (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom

/-- The row map obtained after applying an additive functor termwise. -/
@[stacks 015J "mapped row of a Cartan-Eilenberg resolution map"]
noncomputable abbrev mappedRow
    (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    (I.mapBicomplex F).flip.X q ⟶ (J.mapBicomplex F).flip.X q :=
  ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map (mapped f F)).f q

end CochainComplex.CartanEilenbergResolution.Map

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B]

end CochainComplex.CartanEilenbergResolution.Bundled
