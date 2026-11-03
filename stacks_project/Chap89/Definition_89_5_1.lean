/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.Normalized
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 89.5.1: Let `S` be a scheme. Let `X` be a decent algebraic space over `S`
satisfying the equivalent conditions of Morphisms of Spaces, Lemma 67.49.1. Let `x ∈ |X|`
be a closed point. The normalized blowup of `X` at `x` is the composition `X'' ⟶ X' ⟶ X`
where `X' ⟶ X` is the blowup of `X` at `x` (Definition 89.4.1) and `X'' ⟶ X'` is the
normalization of `X'`. -/

