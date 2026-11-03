/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Birational.GenericPointPullback

/-!
# Base change of a birational morphism along a generic stalk

A birational morphism of decent algebraic spaces with finitely many irreducible
components becomes an isomorphism after base change to `Spec(𝒪_{Y, y})` at a
generic point of an irreducible component of the target.
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.22.3: Let `S` be a scheme. Let `f : X ⟶ Y` be a birational morphism of
algebraic spaces over `S` which are decent and have finitely many irreducible
components. If `y ∈ genericPoints Y`, then the base-change projection
`pullback.snd f (fromSpecStalk ιY v)` is an isomorphism, where `ιY` is a
schematic open immersion chart of `y`. -/

end AlgebraicGeometry.AlgebraicSpace
