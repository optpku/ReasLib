/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quotient.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.SpaceComparison

/-!
# Atlas comparison squares for modules on a quotient stack

The atlas square of `[U / R]` supplies a 2-cell `x ∘ s ⟶ x ∘ t`. Together with
the canonical small-étale comparison morphisms, this gives a diagram of modules
on `R_étale` and a compatibility predicate for maps of atlas restrictions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)

namespace RespectsComparisons

end RespectsComparisons

end AlgebraicGeometry.GroupoidsOver
