/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ample.Relative.BaseChange
import StacksCheckRecall

/-!
# Lemma 71.14.3

Relative ampleness of an invertible module on an algebraic space is stable
under base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicSpace CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 71.14.3: Let S be a scheme. Let f : X ⟶ Y be a morphism of algebraic
spaces over S. Let L be an invertible 𝒪_X-module. Let Y' ⟶ Y be a morphism of
algebraic spaces over S. Let f' : X' ⟶ Y' be the base change of f, and denote L'
the pullback of L to X'. If L is f-ample, then L' is f'-ample. -/

end AlgebraicGeometry.AlgebraicSpace
