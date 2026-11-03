/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.DerivedPages
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.DerivedFunctor

/-!
# Derived-page functors for Cartan--Eilenberg resolutions

The pointwise comparisons between the initial pages of a Cartan--Eilenberg resolution and
right-derived functors are assembled into natural isomorphisms on bundled resolutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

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
