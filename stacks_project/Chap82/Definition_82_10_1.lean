/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 82.10.1: In Situation 82.2.1, for good `X, Y / B`, a flat
morphism `f : X ⟶ Y` over `B` of relative dimension `r` induces the additive
map `f^* : Z_k(Y) → Z_{k+r}(X)` defined by locally finite sums of associated
cycles of scheme-theoretic inverse images. -/

/- For an integral closed subspace `Z` of `δ`-dimension `k`, the pullback of
its generator is the associated `(k + r)`-cycle of its scheme-theoretic
inverse image, as justified by Lemma 82.9.1. -/

/- For `α = ∑ n_i [Z_i]`, the coefficients of `f^* α = ∑ n_i f^*[Z_i]`
are given by the locally finite sum below. Local finiteness is Lemma 82.9.2. -/

