/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing.Closed

/-!
# Lemma 81.13.3

In Situation 81.13.2, the kernel-pair coequalizer of `Y = X' ⨿ Z → X` exists
in algebraic spaces over `S`. The structure morphism `X₁ ⟶ X` is a finite
universal homeomorphism, an isomorphism over the complementary open `U`, and
the closed immersion `Z ⟶ X` lifts through `X₁`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.KernelPairCoequalizer

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing

variable {S : Scheme.{u}} {X X' Z : AlgebraicSpace S}

section

variable (f : X' ⟶ X) (i : Z ⟶ X) [IsLocallyNoetherian X]
  [IsClosedImmersion i] 

/- Lemma 81.13.3: the kernel-pair coequalizer of `X' ⨿ Z ⟶ X` exists. -/

end

end AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing
