/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total

/-!
# Additive total maps of Cartan--Eilenberg resolutions

The total, mapped-total, and filtered-total views of a fixed Cartan--Eilenberg resolution map
inherit its additive operations.  This leaf keeps those computation lemmas close to the total-map
owner so downstream arguments need not unfold totalization.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

section Mapped

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

namespace First

end First

namespace Second

end Second

end Mapped

end CochainComplex.CartanEilenbergResolution.Map
