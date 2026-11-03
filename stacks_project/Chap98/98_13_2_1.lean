/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.SmoothOnPredeformations
import StacksCheckRecall

/-!
# Equation-smooth 1-morphisms of groupoid fibrations

Stacks tag 07XS: a 1-morphism of categories fibred in groupoids over a locally
Noetherian base satisfies (equation-smooth) when it induces a smooth map of
predeformation categories at every finite-type field-valued point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- 98.13.2.1: for all fields `k` of finite type over `S` and all `x0` in the
fibre of `X` over `Spec(k)`, the map of predeformation categories
`ℱ_{X, k, x0} ⟶ ℱ_{Y, k, f(x0)}` is smooth. -/

end AlgebraicGeometry.Groupoids.Hom
