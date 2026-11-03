/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat.Specialization
import StacksCheckRecall

/-!
# Specializations lift along flat morphisms of algebraic spaces

If `x' ⤳ x` on the points of an algebraic space and the pair `(X, x')`
satisfies the equivalent finite-above conditions of Lemma 68.4.5, then
every flat morphism of algebraic spaces lifts that specialization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.7.4: Let `S` be a scheme. Let `f : Y ⟶ X` be a flat morphism of
algebraic spaces over `S`. Let `x, x' : Points X` and assume `x' ⤳ x`, i.e.,
`x` is a specialization of `x'`. Assume the pair `(X, x')` satisfies
`forallAffineEtaleFiniteAbove X x'`. Then for every `y : Points Y` with
`Points.map f y = x`, there exists a point `y' : Points Y` with `y' ⤳ y` and
`Points.map f y' = x'`. -/

end AlgebraicGeometry.AlgebraicSpace
