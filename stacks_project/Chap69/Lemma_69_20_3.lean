/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.Proper
import StacksCheckRecall

/-!
# Lemma 69.20.3

Cohomology of a coherent module on an algebraic space proper over a Noetherian
affine base is a finite module.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.20.3: if `A` is a Noetherian ring, `f : X ⟶ ofOver (Over.mk σA)` is a proper
morphism of algebraic spaces to `Spec(A)` over a scheme `S`, and `F` is a coherent `𝒪_X`-module,
then `cohomologyOver σA f F i` is a finite `A`-module for every `i : ℕ`. Here
`ofOver (Over.mk σA)` is `Spec(A)` as an algebraic space over `S`, and `cohomologyOver` is the
`A`-module `H^i(X, F)`. -/

