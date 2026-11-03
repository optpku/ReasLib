/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Big

/-!
# Structure sheaf on the big étale site of an algebraic space

The sheaf `𝒪` on `(Spaces/X)_étale` is `U ↦ Γ(U, 𝒪_U)`, obtained by evaluating the
spaces-étale structure sheaf of `U` at the terminal object `U/U`. Restriction is the
map on global sections induced by a morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Big

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Etale.Big
