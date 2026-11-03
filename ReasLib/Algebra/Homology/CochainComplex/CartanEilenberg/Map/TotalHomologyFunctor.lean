/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalFunctor
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalHomology

/-!
# Homology functors of Cartan--Eilenberg totals

Mapped-total cohomology and both filtered-total cohomologies are functors on bundled
Cartan--Eilenberg resolutions.  This neutral leaf does not import derived-category comparisons.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B) [F.Additive]

namespace First

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution.Bundled
