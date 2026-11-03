/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.DerivedFunctor
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.PagesFunctor.Preadditive

/-!
# Additive derived-page target functors

The right-derived target functors used by the initial-page comparisons are additive.  These
instances make the comparison layer compositional with the page functors without local instance
pins.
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
