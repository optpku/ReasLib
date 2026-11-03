/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.FlatBaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.11.2 (Flat base change) (1): for a cartesian square of algebraic spaces over a
scheme `S`, with `g` flat and `f` quasi-compact and quasi-separated, and `ℱ` a quasi-coherent
`𝒪_X`-module, the Cohomology-on-Sites 21.15.1 base-change map
`g^* R^i f_* ℱ ⟶ R^i f'_* ((g')^* ℱ)` is an isomorphism for every `i ≥ 0`. -/

/- Lemma 69.11.2 (Flat base change) (2): if in addition `Y = Spec A` and `Y' = Spec B` over
`S`, then `H^i(X, ℱ) ⊗_A B` identifies with `H^i(X', (g')^* ℱ)`. -/

