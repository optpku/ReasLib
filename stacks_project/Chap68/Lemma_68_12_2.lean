/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Specialization
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.12.2: Let `S` be a scheme. Let `X` be a decent algebraic space over
`S`. Let `x, x' : Points X` and assume `x' ⤳ x`, i.e., `x` is a specialization of
`x'`. Then for every étale morphism `φ : ofOver U ⟶ X` from a scheme `U` and any
`u : U.left` with `Points.mapOfOver φ u = x`, there exists a point `u' : U.left`
with `u' ⤳ u` and `Points.mapOfOver φ u' = x'`. -/

