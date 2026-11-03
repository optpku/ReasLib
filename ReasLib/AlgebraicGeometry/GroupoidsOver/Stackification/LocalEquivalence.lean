/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.Construction
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift

/-! # Actual local witnesses after replacing the stackification Hom types by small codes -/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor.StackificationConstruction
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Stackification

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X]
variable (p : X ⥤ Over S) (χ : p.Cleavage) [Functor.IsFibered.InGroupoids p]

end AlgebraicGeometry.GroupoidsOver.Stackification
