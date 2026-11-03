/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total

/-!
# Total-complex functors on Cartan--Eilenberg resolutions

Raw totals, bounded-below totals, mapped totals, and the two standard filtered totals are
assembled into functors on the category of bundled Cartan--Eilenberg resolutions.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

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
