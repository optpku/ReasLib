/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.PagesFunctor
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived

/-!
# Derived target functors for Cartan--Eilenberg pages

This leaf packages the right-derived targets of the two initial-page comparisons as functors on
bundled Cartan--Eilenberg resolutions.  Its computation API lets downstream users work directly
with source complexes and source maps without unfolding composite functors.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

namespace First.Derived

end First.Derived

namespace Second.Derived

end Second.Derived

end CochainComplex.CartanEilenbergResolution.Bundled
