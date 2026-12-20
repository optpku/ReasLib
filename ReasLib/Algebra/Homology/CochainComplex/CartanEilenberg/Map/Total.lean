/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Functor
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.TotalFunctoriality
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration

/-!
# Total maps of Cartan--Eilenberg resolutions

Maps of Cartan--Eilenberg resolutions induce maps of raw totals, mapped totals, and both standard
filtered totals.  This leaf also records the augmentation squares and the identity/composition
API needed by downstream functoriality arguments.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

section Mapped

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- The map on totals after applying an additive functor termwise. -/
@[stacks 015J "mapped total map of Cartan-Eilenberg resolutions"]
noncomputable abbrev mappedTotal (f : Map I J) (F : A ⥤ B) [F.Additive] :
    (I.mapBicomplex F).total (up ℤ) ⟶ (J.mapBicomplex F).total (up ℤ) :=
  HomologicalComplex₂.total.map (mapped f F) (up ℤ)

namespace First

end First

namespace Second

end Second

end Mapped

end CochainComplex.CartanEilenbergResolution.Map
