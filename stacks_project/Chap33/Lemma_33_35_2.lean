/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hyperplane
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 33.35.2: if `k` is a field, `1 ≤ n`, and `i : H ⟶ ℙ^n_k` is a hyperplane, then there
exists a projective-space model `ℙ^(n - 1)_k` together with an isomorphism `φ : ℙ^(n - 1)_k ≅ H`
over `Spec (CommRingCat.of k)` such that the pullback of `i^*𝒪(1)` along `φ` is isomorphic to
`𝒪(1)` on `ℙ^(n - 1)_k`. -/

