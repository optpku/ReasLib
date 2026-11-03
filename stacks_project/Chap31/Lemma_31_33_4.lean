/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Pushforward
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 31.33.4: for a blowup `b : S' ⟶ S`, an affine `S`-morphism `g : X ⟶ Y`,
and a quasicoherent module `ℱ` on `X`, pushforward along the base change of `g` carries the
strict transform of `ℱ` to an object isomorphic to the strict transform of its pushforward. -/

