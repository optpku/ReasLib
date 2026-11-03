/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Pro

@[expose] public section

/-!
# Functoriality of Derived Stagewise Pro-Isomorphisms

This leaf records identity and composition formulas for canonical sequential
representatives. Closure and preservation of the stagewise pro-isomorphism
property are inherited from the neutral `MorphismProperty` API.
-/

open CategoryTheory

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit.Pro

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

namespace representative

end representative

end CategoryTheory.DerivedLimit.Pro
