/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Units

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Small

/- The additive presheaf and sheaf of units on the small etale site. -/
#check (unitsAddPresheaf : ∀ X : Scheme.{u},
  X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})

end AlgebraicGeometry.Scheme.Etale.Small
