/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DescentLocus
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 76.53.1: Let `S` be a scheme and let `f : X ⟶ Y` be a flat proper
morphism of finite presentation of algebraic spaces over `S`. Let `E` be a
finite locally free `𝒪_X`-module. Assume that `𝒪_{Y'} ⟶ f'_* 𝒪_{X'}` is an
isomorphism for every base change `g : Y' ⟶ Y`. Then there exists an immersion
`j : Z ⟶ Y` of finite presentation such that `g` factors through `Z` if and
only if `(g')^* E` is the pullback of some finite locally free `𝒪_{Y'}`-module. -/

