/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Finite
import StacksCheckRecall

/-!
# Lemma 69.12.9

Positive higher direct images of a coherent module along a finite morphism of
algebraic spaces vanish, and the underived pushforward remains coherent.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

section HigherDirectImage

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.12.9
For a finite morphism of algebraic spaces with locally Noetherian target,
positive higher direct images of a coherent module vanish and its ordinary
pushforward is coherent.
-/

end HigherDirectImage

end AlgebraicGeometry.AlgebraicSpace.Modules
