/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.FiniteSurjective
import StacksCheckRecall

/-!
# Lemma 69.17.1

The pushforward of the structure sheaf of the inverse image of a closed
immersion along a finite surjective morphism of locally Noetherian algebraic
spaces is a coherent module of full étale-site support.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 69.17.1 (1): if `f : Y ⟶ X` is a finite surjective morphism of algebraic spaces
over a scheme `S` with `X` locally Noetherian, and `i : Z ⟶ X` is a closed immersion,
then `f'_* 𝒪_{Z'}` is a coherent `𝒪_Z`-module, where `Z'` is `inverseImage f i` and
`f'` is `inverseImageTo f i`. -/

/- Lemma 69.17.1 (2): under the same hypotheses, the étale-site support of `f'_* 𝒪_{Z'}`
equals `|Z|`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
