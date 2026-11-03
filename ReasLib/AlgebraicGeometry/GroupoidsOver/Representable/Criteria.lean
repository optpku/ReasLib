/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.FiberPair
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Setoids

/-!
# A fiberwise criterion for morphisms representable by algebraic spaces

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` is
representable by algebraic spaces exactly when it is faithful on every fibre
and every fiber-pair isomorphism-class presheaf is an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
