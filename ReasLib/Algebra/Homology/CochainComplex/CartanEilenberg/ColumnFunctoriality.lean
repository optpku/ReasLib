/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Augmentation
public import ReasLib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.ColumnTransport

/-!
# Functoriality of Cartan--Eilenberg column resolutions

The horizontal differential of a Cartan--Eilenberg double complex transports across the chosen
column comparisons to a morphism of injective resolutions.  This file owns that morphism and its
compatibility with the mapped column-homology comparison.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K : CochainComplex.Plus A}

/-- The morphism between chosen column resolutions induced by a horizontal differential of the
Cartan--Eilenberg double complex. -/
@[stacks 015J "the morphism between chosen column resolutions"]
noncomputable abbrev Column.resolutionMap
    (I : CartanEilenbergResolution K) (p r : ℤ) :
    (I.columnResolution p).cochainComplex ⟶ (I.columnResolution r).cochainComplex :=
  HomologicalComplex₂.Column.Transport.d I.bicomplex
    (fun p => Column.resolutionIso I p) p r

section Map

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [CategoryWithHomology B]

namespace Column.mapResolutionHomologyIso

end Column.mapResolutionHomologyIso

end Map

end CochainComplex.CartanEilenbergResolution
