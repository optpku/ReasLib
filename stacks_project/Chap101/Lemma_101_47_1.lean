/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Specialization
import StacksCheckRecall

/-!
# Specializations along a smooth algebraic-space chart

A specialization of points of an algebraic stack lifts through a smooth morphism
from an algebraic space, provided the generizing point has a quasi-compact
field-valued representative.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.47.1: A specialization `x' ⤳ x` of algebraic-stack points lifts
through a smooth morphism `f : U.toGroupoids ⟶ X` at every point `u` above `x`,
provided `x'` has a quasi-compact field-valued representative. The lift `u'`
satisfies `u' ⤳ u` and `Points.mapSpace f u' = x'`. -/

/- The equivalent hypothesis requires every field-valued representative of `x'`
to be quasi-compact. -/

end AlgebraicGeometry.AlgebraicStack
