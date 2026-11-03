/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.LowerShriek.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Square

/-! # Derived lower shriek and étale base change

Exact extension by zero induces a functor on unbounded derived module categories.
Its canonical base-change isomorphism commutes with étale restriction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits CategoryTheory.Functor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

section BaseChange

variable {X' Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable [Etale f] [Etale f'] [Etale g] [Etale h]

end BaseChange

variable {V : AlgebraicSpace S}
variable (j : U ⟶ X) [Etale j] (v : V ⟶ X) [Etale v]

end AlgebraicGeometry.AlgebraicSpace.Modules
