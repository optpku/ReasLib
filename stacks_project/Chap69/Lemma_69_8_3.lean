/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.AffinePushforward
import StacksCheckRecall

/-!
# Lemma 69.8.3

Étale cohomology of a quasi-coherent module is preserved by pushforward along an affine
morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 69.8.3: let `S` be a scheme. Let `f : X ⟶ Y` be an affine morphism of algebraic
spaces over `S`. Let `F` be a quasi-coherent `𝒪_X`-module. Then `H^i(X, F)` is isomorphic
to `H^i(Y, f_* F)` for all `i ≥ 0`. -/

end AlgebraicGeometry.AlgebraicSpace
