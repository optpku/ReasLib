/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages

/-!
# Initial-page functors on Cartan--Eilenberg resolutions

The first two pages associated with either standard filtration are assembled into functors on
bundled Cartan--Eilenberg resolutions.  This is the functorial owner behind the pointwise maps in
`CartanEilenbergResolution.Map.First` and `CartanEilenbergResolution.Map.Second`.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [CategoryWithHomology B]

namespace First

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution.Bundled
