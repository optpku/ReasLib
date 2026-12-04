/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.LocallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallFunctoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Algebraic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# Groupoid quotients and immersions

This module re-exports the setup for restricting algebraic-space groupoids to
locally closed subspaces, the functoriality of small fppf quotient stacks, and
the theory of their algebraicity. It also re-exports the open, closed, and
locally closed immersion properties for representable morphisms of categories
fibred in groupoids, as tested on the representing algebraic-space morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
