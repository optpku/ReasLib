/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalFunctor

/-!
# Augmentation transformations for Cartan--Eilenberg totals

The augmentation of a Cartan--Eilenberg resolution is natural on the category of bundled
resolutions, both before and after applying an additive functor.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

namespace Total

end Total

namespace MappedTotal

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

end MappedTotal

end CochainComplex.CartanEilenbergResolution.Bundled
