/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiDM.Cover

/-!
# Covering characterizations of locally quasi-finite morphisms of algebraic stacks

A morphism of algebraic stacks is locally quasi-finite precisely when it is
quasi-DM and locally quasi-finite algebraic-space maps into 2-fibre products
remain locally quasi-finite after composing to the test space, equivalently
when those 2-fibre products admit a surjective, flat, locally of finite
presentation, locally quasi-finite algebraic-space cover whose composite to
the test space is locally quasi-finite.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.LocallyQuasiFinite

namespace forallSpaceMaps

end forallSpaceMaps

namespace existsCoverOver

end existsCoverOver

namespace existsCoverOnPullbacks

end existsCoverOnPullbacks

namespace existsCoverOverFppf

end existsCoverOverFppf

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicStack.LocallyQuasiFinite
