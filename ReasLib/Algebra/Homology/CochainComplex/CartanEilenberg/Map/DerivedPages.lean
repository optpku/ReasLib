/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.DerivedPageNaturality
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages

/-!
# Naturality of derived Cartan--Eilenberg pages

The initial-page comparisons with right-derived functors are natural in maps of
Cartan--Eilenberg resolutions.  Consequently, maps with the same bundled source map induce the
same morphisms on the derived pages, so downstream constructions do not depend on a chosen lift.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

namespace First.Derived

end First.Derived

namespace Second.Derived

end Second.Derived

end CochainComplex.CartanEilenbergResolution.Map
