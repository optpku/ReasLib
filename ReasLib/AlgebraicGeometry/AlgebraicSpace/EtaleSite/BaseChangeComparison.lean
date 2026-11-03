/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos

/-! Comparisons between inverse and direct image functors in cartesian squares
of algebraic spaces and on their small étale topoi. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MorphismOfTopoiIn
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
section
variable {S : Scheme.{u}} {X Y X' Y' : AlgebraicSpace S}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)

variable (F : Sheaf (smallEtaleTopology X) (Type (u + 1)))

end
section
variable {S : Scheme.{u}} {X Y Y' : AlgebraicSpace S}
variable (f : X ⟶ Y) (g : Y' ⟶ Y)
variable (F : Sheaf (smallEtaleTopology X) (Type (u + 1)))

end
end AlgebraicGeometry.AlgebraicSpace
