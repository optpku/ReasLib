/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.AffineBaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 69.11.1: for every cartesian diagram 69.11.0.1 and every quasi-coherent module,
the canonical base-change comparison along an affine morphism is an isomorphism. -/

section

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Affine f]

/- Pushforward along an affine morphism preserves quasi-coherence. -/

end

section

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.11.1 (2): along an affine morphism of algebraic spaces, `R^i f_* ℱ` vanishes for
`0 < i`; together with `rightDerivedZeroIsoSelf` this is `f_* ℱ ≅ Rf_* ℱ`. -/

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Affine f]

end

/- Lemma 69.11.1 (3): for every cartesian diagram 69.11.0.1, `g^* f_* ℱ` is isomorphic to
`f'_* (g')^* ℱ`. -/

