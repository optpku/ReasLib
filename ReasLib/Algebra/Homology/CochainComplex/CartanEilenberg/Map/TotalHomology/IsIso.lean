/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalHomology
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total.IsIso

/-!
# Isomorphism views of Cartan--Eilenberg total homology maps

Homology of a mapped total, or of either standard filtered total, inherits isomorphisms from the
underlying resolution map.  This leaf keeps those consequences available without importing any
derived-category comparison layer.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

namespace First

end First

namespace Second

end Second

section Bundled

variable {X Y : CochainComplex.CartanEilenbergResolution.Bundled A}

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B) [F.Additive] (n : ℤ)

end Bundled

end CochainComplex.CartanEilenbergResolution.Map
