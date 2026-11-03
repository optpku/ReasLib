/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Connected
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Derived lower shriek of constant modules on the polynomial site

For any commutative ring map, the canonical derived constant-colimit counit on the
polynomial site is invertible.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.DerivedColimit
open scoped CategoryTheory

universe u q q'

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (Algebra.PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((Algebra.PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

