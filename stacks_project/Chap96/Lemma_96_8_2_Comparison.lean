/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.RingedTopos.Representable

@[expose] public section
open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory
universe u

namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}
variable {𝒳 : GroupoidsOver S} {X : Over S}  (τ : StandardTopology)

end AlgebraicGeometry.GroupoidsOver
