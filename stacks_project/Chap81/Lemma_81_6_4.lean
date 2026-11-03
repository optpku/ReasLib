/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianSquare
import StacksCheckRecall

/-!
# Lemma 81.6.4

In a commutative diagram of algebraic spaces, if the left and outer squares
are cartesian and the bottom-left map is surjective étale, then the right
square is cartesian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 81.6.4: Let `S` be a scheme. Let `A ⟶ C ⟶ E` over `B ⟶ D ⟶ F` be a
commutative diagram of algebraic spaces over `S`. If the left square `A, B, C, D`
and the outer square `A, B, E, F` are cartesian and `B ⟶ D` is surjective étale,
then the right square `C, D, E, F` is cartesian. -/

end AlgebraicGeometry.AlgebraicSpace
