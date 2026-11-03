/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalFunctor

/-!
# Additive total functors of Cartan--Eilenberg resolutions

The raw, bounded-below, mapped, and filtered total functors carry canonical additive structures.
Keeping these instances in a dedicated leaf makes additive downstream constructions inferable
without local `letI` declarations.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

section Mapped

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

namespace First

end First

namespace Second

end Second

end Mapped

end CochainComplex.CartanEilenbergResolution.Bundled
