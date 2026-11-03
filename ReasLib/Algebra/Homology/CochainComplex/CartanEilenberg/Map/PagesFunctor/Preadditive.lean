/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.PagesFunctor

/-!
# Additive initial-page functors of Cartan--Eilenberg resolutions

The page-one complexes and page-two entries assembled on bundled resolutions inherit additivity
from the page-map API.  These instances are kept separate from the page definitions so clients
can import the computation layer without changing the neutral functor owner.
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
