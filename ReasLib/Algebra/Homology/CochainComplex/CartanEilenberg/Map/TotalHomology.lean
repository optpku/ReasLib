/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total

/-!
# Homology maps of Cartan--Eilenberg totals

Maps of Cartan--Eilenberg resolutions induce maps on mapped-total cohomology and on the
cohomology of either filtered total.  These constructions are independent of derived-category
comparisons and therefore live in this neutral leaf.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

/-- The map induced on the cohomology of a mapped Cartan--Eilenberg total. -/
@[stacks 015J "map on a Cartan-Eilenberg mapped-total abutment"]
noncomputable abbrev mappedTotalHomology
    (f : Map I J) (F : A ⥤ B) [F.Additive] (n : ℤ) :
    HomologicalComplex.homology ((I.mapBicomplex F).total (up ℤ)) n ⟶
      HomologicalComplex.homology ((J.mapBicomplex F).total (up ℤ)) n :=
  HomologicalComplex.homologyMap (mappedTotal f F) n

namespace First

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution.Map
