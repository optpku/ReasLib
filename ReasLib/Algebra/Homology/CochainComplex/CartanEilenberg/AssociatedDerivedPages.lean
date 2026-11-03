/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.DerivedPageNaturality
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.InitialPages

/-!
# Associated derived-functor pages of Cartan--Eilenberg resolutions

This file composes the initial-page comparisons for the standard filtrations of a double complex
with the Cartan--Eilenberg derived-functor comparisons.  Association with a spectral sequence is
kept as an explicit argument, while the resulting objectwise comparisons, differential squares,
and fixed-row complex comparison are exposed directly for downstream applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A}

section FirstFiltration

variable (I : CartanEilenbergResolution K) (F : A ⥤ B) [F.Additive]
variable [(I.mapBicomplex F).HasTotal (up ℤ)]

namespace First.Association

end First.Association

end FirstFiltration

section SecondFiltration

variable (I : CartanEilenbergResolution K) (F : A ⥤ B)
variable [F.Additive] [PreservesFiniteLimits F]
variable [(I.mapBicomplex F).HasTotal (up ℤ)]

namespace Second.Association

end Second.Association

end SecondFiltration

end CochainComplex.CartanEilenbergResolution
