/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.IsoComma
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Equivalences of quotient stacks

The canonical morphism of fppf quotient stacks induced by a morphism of groupoids
is an equivalence exactly when the source is a restriction and the iso-comma
structure map is locally surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
