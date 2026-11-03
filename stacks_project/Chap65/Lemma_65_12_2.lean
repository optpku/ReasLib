/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Lemma_65_12_4_Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Composition
import StacksCheckRecall

/-!
# Composition of immersions of algebraic spaces

A composition of immersions, closed immersions, or open immersions of algebraic
spaces over a scheme `S` is again an immersion, closed immersion, or open
immersion respectively.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 65.12.2 (1): a composition of immersions of algebraic spaces over a scheme `S` is an
immersion of algebraic spaces over `S`. -/

/- Lemma 65.12.2 (2): a composition of closed immersions of algebraic spaces over a scheme `S`
is a closed immersion of algebraic spaces over `S`. -/

/- Lemma 65.12.2 (3): a composition of open immersions of algebraic spaces over a scheme `S` is
an open immersion of algebraic spaces over `S`. -/

end AlgebraicGeometry.AlgebraicSpace
