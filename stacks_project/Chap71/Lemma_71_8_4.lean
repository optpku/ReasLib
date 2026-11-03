/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Presentation
import StacksCheckRecall

/-!
# Invertible modules on regular Noetherian separated algebraic spaces

On a regular Noetherian separated algebraic space, every invertible sheaf is
isomorphic to the difference sheaf of two effective Cartier divisors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory.isInvertibleObject (inverse)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 71.8.4: Let `S` be a scheme. Let `X` be a regular Noetherian separated
algebraic space over `S`. Then every invertible `𝒪_X`-module is isomorphic to
`𝒪_X(D - D') = 𝒪_X(D) ⊗ 𝒪_X(D')^{⊗ -1}` for some effective Cartier divisors
`D, D'` in `X`. Separatedness is absolute. -/

/- The difference sheaf `𝒪_X(D - D')` is isomorphic to
`𝒪_X(D) ⊗ 𝒪_X(D')^{⊗ -1}`. -/

end AlgebraicGeometry.AlgebraicSpace
