/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Hom
public import stacks_project.Chap76.Lemma_76_9_2_Thickening
import StacksCheckRecall

/-!
# Morphisms of thickenings of algebraic spaces from algebra maps

A compatible map of `𝒪_B`-algebras on the spaces-étale sites of thickenings
`X ⊂ X'` and `Y ⊂ Y'` is uniquely `(f')^♯` for a morphism of thickenings
`(f, f')` over `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Thickening

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

/- Lemma 76.9.2: Let `S` be a scheme. Let `B` be an algebraic space over `S`.
Let `iX : X ⟶ X'` and `iY : Y ⟶ Y'` be thickenings of algebraic spaces over `B`,
and let `f : X ⟶ Y` be a morphism of algebraic spaces over `B`. Given any map
`α` of `sX⁻¹ 𝒪_B`-algebras `f_{spaces,étale}⁻¹ 𝒪_{Y'} ⟶ 𝒪_{X'}` on `X_spaces,étale`
making the square with `f^♯`, `iX^♯`, and `iY^♯` commute, there exists a unique
morphism `f' : X' ⟶ Y'` of thickenings over `B` such that `α = (f')^♯`. -/

end AlgebraicGeometry.AlgebraicSpace.Thickening
