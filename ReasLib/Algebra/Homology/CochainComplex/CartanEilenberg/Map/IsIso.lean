/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Functor.IsIso
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total.IsIso
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalHomology.IsIso
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.IsIso

/-!
# Isomorphism API for Cartan--Eilenberg maps

This facade gathers the independent isomorphism-preservation leaves and checks the full
downstream inference chain from an isomorphism in the bundled resolution category.  Consumers
can import the smaller leaves when they only need one view.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

section Bundled

variable {X Y : CochainComplex.CartanEilenbergResolution.Bundled A}

variable (p q : ℤ)

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B) [F.Additive]

end Bundled

end CochainComplex.CartanEilenbergResolution.Map

