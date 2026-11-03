/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Diagonal
import StacksCheckRecall

/-! # Diagonals of the finite-part presheaf -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

/- Lemma 79.12.7: The finite-part presheaf of an arbitrary morphism of algebraic spaces
has a relative diagonal that is representable by schemes and an open immersion,
and an absolute diagonal that is representable by schemes. -/
