/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage.Affine
import StacksCheckRecall

/-!
# Lemma 69.8.2

Positive-degree higher direct images of quasi-coherent modules vanish along
affine morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.8.2: let `S` be a scheme. Let `f : X ⟶ Y` be an affine morphism of algebraic
spaces over `S`. Then `R^i f_* F = 0` for `i > 0` and any quasi-coherent `𝒪_X`-module `F`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
