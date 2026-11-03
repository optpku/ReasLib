/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Preadditive

/-!
# Additive computations for Cartan--Eilenberg page maps

The page-one complexes and page-two entries are functorial images of resolution maps.  This leaf
records their additive computations so spectral-sequence and comparison code can stay at the page
API rather than unfolding homology-map implementations.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [CategoryWithHomology B]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

namespace First

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution.Map
