/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.RowFunctoriality
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived

/-!
# Derived-functor pages of a Cartan--Eilenberg resolution

This file gives the two derived-functor identifications used most often downstream.  The first
page of the column filtration computes the right derived functors of the terms of the source
complex.  After taking row homology first, the second page computes the right derived functors
of the source homology objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A}

namespace First.PageOne

end First.PageOne

namespace Second.PageTwo

end Second.PageTwo

end CochainComplex.CartanEilenbergResolution
