/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.Affine
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.Pushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.PuncturedAffineSpace
open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Exercise 111.42.6 (1): the canonical morphism from punctured affine space to projective space
is affine and surjective. -/

/- Exercise 111.42.6 (2): the pushforward of the structure sheaf is the coproduct of all
integer twists of the projective-space structure sheaf. -/

/- Exercise 111.42.6 (3): the graded-module version identifies the pushforward of the restricted
associated sheaf with the coproduct of the associated sheaves of all grading shifts. -/

